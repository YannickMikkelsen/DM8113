module Parameterized.Core.IndexedFree where
  
open import Data.Maybe using (Maybe; just; nothing)
open import Level using (Level; _⊔_; suc; zero)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; trans)

postulate
  funext : ∀ {a b} {A : Set a} {B : A → Set b} {f g : (x : A) → B x} → (∀ x → f x ≡ g x) → f ≡ g



------------------------------------------------------------------------
-- Free indekseret monade: Free Σ A i j = beregning fra tilstand i til j

{-# NO_POSITIVITY_CHECK #-}
data Free {l : Level} {I : Set}
          (Σ : (I → I → Set l) → (I → I → Set l))
          (A : Set l) : I → I → Set l where
  pure : ∀ {i}   → A → Free Σ A i i
  op   : ∀ {i j} → Σ (Free Σ A) i j → Free Σ A i j

record Functor {l : Level} {I : Set}
               (F : (I → I → Set l) → (I → I → Set l)) : Set (suc l) where
  field
    fmap : ∀ {X Y} {j j'} → (∀ {i} → X i j → Y i j') → ∀ {i} → F X i j → F Y i j'

open Functor ⦃...⦄

{-# TERMINATING #-}
_>>=_ : ∀ {l} {I : Set} {Σ : (I → I → Set l) → (I → I → Set l)} {A B : Set l}
        ⦃ _ : Functor Σ ⦄ {i j k}
      → Free Σ A i j → (A → Free Σ B j k) → Free Σ B i k
pure x >>= f = f x
op s   >>= f = op (fmap (λ m → m >>= f) s)

{-# TERMINATING #-}
fold : ∀ {I} {Σ : (I → I → Set₁) → (I → I → Set₁)} {C : I → I → Set₁} ⦃ _ : Functor Σ ⦄
         {A : Set₁} {j : I}
     → (A → C j j)
     → (∀ {a} → Σ C a j → C a j)
     → ∀ {i} → Free Σ A i j → C i j
fold gen alg (pure x) = gen x
fold gen alg (op t)   = alg (fmap (fold gen alg) t)

------------------------------------------------------------------------
-- Signaturer

data _+_ {I : Set} (F G : (I → I → Set₁) → (I → I → Set₁))
         (X : I → I → Set₁) : I → I → Set₁ where
  i₁ : ∀ {i j} → F X i j → (F + G) X i j
  i₂ : ∀ {i j} → G X i j → (F + G) X i j

instance
  Functor+ : ∀ {I} {F G : (I → I → Set₁) → (I → I → Set₁)}
           → ⦃ Functor F ⦄ → ⦃ Functor G ⦄ → Functor (F + G)
  Functor+ = record
    { fmap = λ where
        f (i₁ s) → i₁ (fmap f s)
        f (i₂ s) → i₂ (fmap f s) }

data Fire {I : Set} (K : I → I → Set₁) : I → I → Set₁ where
  fire : ∀ {i j} → K i j → Fire K i j

instance
  fFire : ∀ {I} → Functor (Fire {I})
  fFire = record { fmap = λ where f (fire x) → fire (f x) }

data Abort {I : Set} (K : I → I → Set₁) : I → I → Set₁ where
  abort : ∀ {i j} → Abort K i j

instance
  fAbort : ∀ {I} → Functor (Abort {I})
  fAbort = record { fmap = λ where f abort → abort }

-- Opr: operationen går fra i til m, fortsættelsen fra m til j
data Opr {I : Set} (P : I → I → Set) (Ar : ∀ {i m} → P i m → Set)
         (K : I → I → Set₁) : I → I → Set₁ where
  opr : ∀ {i m j} (p : P i m) → (Ar p → K m j) → Opr P Ar K i j

instance
  fOpr : ∀ {I} {P : I → I → Set} {Ar : ∀ {i m} → P i m → Set}
       → Functor (Opr P Ar)
  fOpr = record { fmap = λ where f (opr p c) → opr p (λ b → f (c b)) }




-- Ligninger (Definition 2.1) -- kun med Free, ingen Term

infix 4 _≐_
data Equation {lΓ} {I : Set} (Σ : (I → I → Set₁) → (I → I → Set₁))
              (Γ : Set lΓ) (A : Set₁) (i j : I) : Set (suc zero ⊔ lΓ) where
  _≐_ : (Γ → Free Σ A i j) → (Γ → Free Σ A i j) → Equation Σ Γ A i j

lhs rhs : ∀ {lΓ} {I : Set} {Σ : (I → I → Set₁) → (I → I → Set₁)} {Γ : Set lΓ}
            {A : Set₁} {i j : I}
        → Equation Σ Γ A i j → Γ → Free Σ A i j
lhs (l ≐ r) = l
rhs (l ≐ r) = r

-- En algebra (C, gen, alg) respekterer ligningen, hvis de to sider
-- foldes til det samme, for enhver tolkning gen af generatorerne.
respects : ∀ {lΓ} {I : Set} {Σ : (I → I → Set₁) → (I → I → Set₁)} {Γ : Set lΓ}
             {A : Set₁} {C : I → I → Set₁} {i j : I} ⦃ _ : Functor Σ ⦄
         → (∀ {a} → Σ C a j → C a j)
         → Equation Σ Γ A i j → Set (suc zero ⊔ lΓ)
respects {A = A} {C = C} {j = j} alg eq =
  ∀ (gen : A → C j j) t →
    fold gen alg (lhs eq t) ≡ fold gen alg (rhs eq t)



