module Unparameterized.Core.Free where

open import Level using (Level; _⊔_; suc; zero)
open import Relation.Binary.PropositionalEquality using (_≡_)

postulate
  funext : ∀ {a b} {A : Set a} {B : A → Set b} {f g : (x : A) → B x}
         → (∀ x → f x ≡ g x) → f ≡ g

record ⊤₁ : Set₁ where
  constructor tt₁

-- Free Σ A = pure A | op (Σ (Free Σ A))
{-# NO_POSITIVITY_CHECK #-}
data Free {l : Level} (Σ : Set l → Set l) (A : Set l) : Set l where
  pure : A → Free Σ A
  op   : Σ (Free Σ A) → Free Σ A

record Functor {l : Level} (F : Set l → Set l) : Set (suc l) where
  field fmap : ∀ {X Y} → (X → Y) → F X → F Y
open Functor ⦃...⦄

{-# TERMINATING #-}
_>>=_ : ∀ {l : Level} {Σ : Set l → Set l} {A B : Set l} ⦃ _ : Functor Σ ⦄ → Free Σ A → (A → Free Σ B) → Free Σ B
pure x >>= k = k x
op f   >>= k = op (fmap (_>>= k) f)

{-# TERMINATING #-}
fold : ∀ {l : Level} {Σ : Set l → Set l} {A B : Set l} ⦃ _ : Functor Σ ⦄ → (A → B) → (Σ B → B) → Free Σ A → B
fold gen alg (pure x) = gen x
fold gen alg (op f)   = alg (fmap (fold gen alg) f)

-- (F + G)
data _+_ (F G : Set₁ → Set₁) (K : Set₁) : Set₁ where
  i₁ : F K → (F + G) K
  i₂ : G K → (F + G) K

instance
  f+ : ∀ {F G} ⦃ _ : Functor F ⦄ ⦃ _ : Functor G ⦄ → Functor (F + G)
  f+ = record { fmap = λ where
    f (i₁ x) → i₁ (fmap f x)
    f (i₂ y) → i₂ (fmap f y) }

infix 4 _≐_
data Equation {lΓ : Level} (Σ : Set₁ → Set₁) (Γ : Set lΓ) (V : Set₁) : Set (suc zero ⊔ lΓ) where
  _≐_ : (Γ → Free Σ V) → (Γ → Free Σ V) → Equation Σ Γ V

lhs rhs : ∀ {lΓ : Level} {Σ : Set₁ → Set₁} {Γ : Set lΓ} {V : Set₁} → Equation Σ Γ V → Γ → Free Σ V
lhs (l ≐ r) = l
rhs (l ≐ r) = r

respects : ∀ {lΓ : Level} {Σ : Set₁ → Set₁} {Γ : Set lΓ} {V C : Set₁} ⦃ _ : Functor Σ ⦄
           → (Σ C → C) → Equation Σ Γ V → Set (suc zero ⊔ lΓ)
respects {V = V} {C = C} alg eq = ∀ (ρ : V → C) t → fold ρ alg (lhs eq t) ≡ fold ρ alg (rhs eq t)

Natural : (Σ : Set₁ → Set₁) ⦃ fΣ : Functor Σ ⦄
          (B : Set) → (∀ {K : Set₁} → (B → K) → Σ K) → Set₂
Natural Σ B o = ∀ {K L : Set₁} (f : K → L) (c : B → K)
                → fmap f (o c) ≡ o (λ b → f (c b))