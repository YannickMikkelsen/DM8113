module Unparameterized.Effects.State where

open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Unparameterized.Core.Free
open import Unparameterized.Core.Lawful
open Functor ⦃...⦄

data StateOp (S : Set) (K : Set₁) : Set₁ where
  get : (S → K) → StateOp S K
  put : S → K → StateOp S K

instance
  fState : ∀ {S} → Functor (StateOp S)
  fState = record { fmap = λ where
    f (get k)   → get (λ s → f (k s))
    f (put s k) → put s (f k) }

PosSt : ∀ {S : Set} {X : Set₁} → StateOp S X → Set
PosSt {S} (get _)   = S
PosSt     (put _ _) = ⊤

childSt : ∀ {S : Set} {X : Set₁} (x : StateOp S X) → PosSt x → X
childSt (get k)   s = k s
childSt (put _ k) _ = k

fmap-∘St : ∀ {S : Set} {X Y Z : Set₁} (g : Y → Z) (f : X → Y) (x : StateOp S X)
         → fmap g (fmap f x) ≡ fmap (λ a → g (f a)) x
fmap-∘St g f (get k)   = refl
fmap-∘St g f (put s k) = refl

fmap-idSt : ∀ {S : Set} {X : Set₁} (x : StateOp S X) → fmap (λ a → a) x ≡ x
fmap-idSt (get k)   = refl
fmap-idSt (put s k) = refl

fmap-congSt : ∀ {S : Set} {X Y : Set₁} (f g : X → Y) (x : StateOp S X)
            → (∀ i → f (childSt x i) ≡ g (childSt x i))
            → fmap f x ≡ fmap g x
fmap-congSt f g (get k)   h = cong get (funext h)
fmap-congSt f g (put s k) h = cong (put s) (h tt)

lawfulState : ∀ {S : Set} → Lawful (StateOp S)
lawfulState = record
  { Pos = PosSt 
  ; child = childSt 
  ; fmap-∘ = fmap-∘St
  ; fmap-id = fmap-idSt 
  ; fmap-cong-child = fmap-congSt 
  }