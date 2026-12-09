module Unparameterized.Effects.Exception where

open import Data.Maybe using (Maybe; just; nothing)
open import Data.Unit using (⊤; tt)
open import Level using (suc; zero; Lift; lift)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
open import Data.Product using (_×_; _,_)

open import Unparameterized.Core.Free
open import Unparameterized.Core.Lawful
open Functor ⦃...⦄

cong₃ : ∀ {a b c d} {A : Set a} {B : Set b} {C : Set c} {D : Set d}
        (f : A → B → C → D) {x y : A} {u v : B} {s t : C}
      → x ≡ y → u ≡ v → s ≡ t → f x u s ≡ f y v t
cong₃ f refl refl refl = refl

data Exc (J : Set → Set₁) (K : Set₁) : Set₁ where
  throw : Exc J K
  end   : {A : Set} → J A → A → Exc J K
  catch : {A : Set} → (J A → K) → K → (A → K) → Exc J K

instance
  fExc : ∀ {J} → Functor (Exc J)
  fExc = record { fmap = λ where
    f (throw)       → throw
    f (end j x)     → end j x
    f (catch b h k) → catch (λ j → f (b j)) (f h) (λ x → f (k x)) }

------------------------------------------------------------------------
-- Algebra for Exc


JΣ : (Σ : Set₁ → Set₁) → (R : Set₁) → Set → Set₁
JΣ Σ R X = X → Free Σ (Maybe R)

H : (Σ : Set₁ → Set₁) → Set₁ → Set₁
H Σ A = Free Σ (Maybe A) → Free Σ (Maybe A)



genH : ∀ {Σ A} → A → H Σ A
genH x = λ hd → pure (just x)

algH : ∀ {Σ A} ⦃ _ : Functor Σ ⦄ → (Exc (JΣ Σ A) + Σ) (H Σ A) → H Σ A
algH (i₁ throw)       = λ hd → hd
algH (i₁ (end j x))   = λ hd → j x
algH (i₁ (catch p h k)) = λ hd → p (λ x → k x hd) (h hd)
algH (i₂ x)           = λ hd → op (fmap (λ m → m hd) x)

hexc' : ∀ {Σ A} ⦃ _ : Functor Σ ⦄ → Free (Exc (JΣ Σ A) + Σ) A → Free Σ (Maybe A)
hexc' m = fold genH algH m (pure nothing)
------------------------------------------------------------------------


-- Gen er nu parametriseret over en vilkårlig funktor Σ
module Gen (Σ : Set₁ → Set₁) 
           ⦃ fΣ : Functor Σ ⦄
           (L : Lawful Σ)
           (D : Set₁) 
           (αD : Σ D → D) where

  open Lawful L

  J : Set → Set₁
  J X = X → D

  ExcSig : Set₁ → Set₁
  ExcSig = Exc J + Σ

  -- bærertypen: "kør med en given handler-fortsættelse hd"
  C : Set₁
  C = D → D

  -- Exc-algebraen. Alt andet (i₂) sendes videre til αD.
  algE : ExcSig C → C
  algE (i₁ throw)         = λ hd → hd
  algE (i₁ (end j x))     = λ hd → j x
  algE (i₁ (catch p h k)) = λ hd → p (λ x → k x hd) (h hd)
  algE (i₂ x)             = λ hd → αD (fmap (λ m → m hd) x)


------------- test

-- module Tests where

--   data Fire (K : Set₁) : Set₁ where
--     fire : K → Fire K

--   instance
--     fFire : Functor Fire
--     fFire = record { fmap = λ where f (fire k) → fire (f k) }



--   J₀ = JΣ Fire ⊤₁
--   S₀ = Exc J₀ + Fire
--   T  = Free S₀ ⊤₁
--   ResultTree = Free Fire (Maybe ⊤₁)

--   run : T → ResultTree
--   run = hexc' {Σ = Fire} {A = ⊤₁}

--   throw' : T
--   throw' = op (i₁ throw)

--   fire' : T → T
--   fire' m = op (i₂ (fire m))

--   end' : J₀ ⊤ → T
--   end' j = op (i₁ (end j tt))

--   catch' : (J₀ ⊤ → T) → T → (⊤ → T) → T
--   catch' p h k = op (i₁ (catch {A = ⊤} p h k))

--   ok : ResultTree
--   ok = pure (just tt₁)

--   fail : ResultTree
--   fail = pure nothing

--   fired : ResultTree → ResultTree
--   fired r = op (fire r)

--   t-pure : run (pure tt₁) ≡ ok
--   t-pure = refl

--   t-throw : run throw' ≡ fail
--   t-throw = refl

--   t-fire : run (fire' (pure tt₁)) ≡ fired ok
--   t-fire = refl

--   t-fire-throw : run (fire' throw') ≡ fired fail
--   t-fire-throw = refl

--   t-catch-end : run (catch' (λ j → end' j) (fire' (pure tt₁)) (λ _ → pure tt₁)) ≡ ok
--   t-catch-end = refl

--   t-catch-throw : run (catch' (λ j → throw') (fire' (pure tt₁)) (λ _ → pure tt₁)) ≡ fired ok
--   t-catch-throw = refl

--   t-k-fejler-ikke-h : run (catch' (λ j → end' j) (fire' (pure tt₁)) (λ _ → throw')) ≡ fail
--   t-k-fejler-ikke-h = refl

--   t-p-fejler-h : run (catch' (λ j → throw') (fire' (pure tt₁)) (λ _ → throw')) ≡ fired ok
--   t-p-fejler-h = refl

--   t-end-bind : run (catch' (λ j → end' j >>= λ _ → fire' (pure tt₁)) (pure tt₁) (λ _ → pure tt₁)) ≡ ok
--   t-end-bind = refl

--   t-throw-bind : run (throw' >>= λ _ → fire' (pure tt₁)) ≡ fail
--   t-throw-bind = refl

--   lhs-catch-bind : T → (⊤ → T) → T
--   lhs-catch-bind m k = catch' (λ j → m >>= λ _ → end' j) throw' k

--   rhs-catch-bind : T → (⊤ → T) → T
--   rhs-catch-bind m k = m >>= λ _ → k tt

--   m-fire : T
--   m-fire = catch' (λ j → throw') (fire' (pure tt₁)) (λ _ → pure tt₁)

--   m-end : T
--   m-end = catch' (λ j → end' j) (fire' (pure tt₁)) (λ _ → pure tt₁)

--   t-catch-bind-A : run (lhs-catch-bind (pure tt₁) (λ _ → throw')) ≡ fail
--   t-catch-bind-A = refl
--   t-catch-bind-A' : run (rhs-catch-bind (pure tt₁) (λ _ → throw')) ≡ fail
--   t-catch-bind-A' = refl

--   t-catch-bind-B : run (lhs-catch-bind throw' (λ _ → fire' (pure tt₁))) ≡ fail
--   t-catch-bind-B = refl
--   t-catch-bind-B' : run (rhs-catch-bind throw' (λ _ → fire' (pure tt₁))) ≡ fail
--   t-catch-bind-B' = refl

--   t-catch-bind-C : run (lhs-catch-bind m-fire (λ _ → throw')) ≡ fired fail
--   t-catch-bind-C = refl
--   t-catch-bind-C' : run (rhs-catch-bind m-fire (λ _ → throw')) ≡ fired fail
--   t-catch-bind-C' = refl

--   t-catch-bind-D : run (lhs-catch-bind m-fire (λ _ → fire' (pure tt₁))) ≡ fired (fired ok)
--   t-catch-bind-D = refl
--   t-catch-bind-D' : run (rhs-catch-bind m-fire (λ _ → fire' (pure tt₁))) ≡ fired (fired ok)
--   t-catch-bind-D' = refl

--   t-catch-bind-E : run (lhs-catch-bind m-end (λ _ → throw')) ≡ fail
--   t-catch-bind-E = refl
--   t-catch-bind-E' : run (rhs-catch-bind m-end (λ _ → throw')) ≡ fail
--   t-catch-bind-E' = refl

--   t-catch-bind-C= : run (lhs-catch-bind m-fire (λ _ → throw')) ≡ run (rhs-catch-bind m-fire (λ _ → throw'))
--   t-catch-bind-C= = refl

--   m-pure : T
--   m-pure = catch' (λ j → pure tt₁) (fire' (pure tt₁)) (λ _ → pure tt₁)

--   t-catch-bind-bad-lhs : run (lhs-catch-bind m-pure (λ _ → throw')) ≡ fail
--   t-catch-bind-bad-lhs = refl

--   t-catch-bind-bad-rhs : run (rhs-catch-bind m-pure (λ _ → throw')) ≡ fired fail
--   t-catch-bind-bad-rhs = refl