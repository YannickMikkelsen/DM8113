module Parameterized.Effects.State where


open import Level using (suc; zero; Lift; lift)
open import Data.Unit using (⊤; tt)

open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Parameterized.Core.IndexedFree
open import Parameterized.Core.Lawful
open Functor ⦃...⦄

ProjL : Set → Set → Set
ProjL I a = I → a

InjL : Set → Set → Set → Set
InjL I a J = I → a → J

-- Én konstruktør pr. operation. K i j er fortsættelsen: den starter i
-- operationens post-indeks og slutter i j (programmets slutindeks).
data StateOp {I : Set} (K : I → I → Set₁) : I → I → Set₁ where
  get : ∀ {i j} {a : Set} (proj : ProjL I a)
       → (a → K i j) → StateOp K i j
  put  : ∀ {i j} {a : Set} (inj : InjL I a I) (val : a)
       → K (inj i val) j → StateOp K i j

fmapSt : ∀ {I} {X Y : I → I → Set₁} {j j'}
       → (∀ {i} → X i j → Y i j')
       → ∀ {i} → StateOp X i j → StateOp Y i j'
fmapSt f (get proj k)    = get proj (λ a → f (k a))
fmapSt f (put inj val k)  = put inj val (f k)

instance
  fState : ∀ {I} → Functor (StateOp {I})
  fState = record { fmap = fmapSt }

------------------------------------------------------------------------
-- Lawful (til Gen)

PosSt : ∀ {I} {X : I → I → Set₁} {i j} → StateOp X i j → Set₁
PosSt (get {a = a} _ _) = Lift (suc zero) a
PosSt (put _ _ _)       = Lift (suc zero) ⊤

ixSt : ∀ {I} {X : I → I → Set₁} {i j} (x : StateOp X i j) → PosSt x → I
ixSt (get {i = i} _ _)         _ = i
ixSt (put {i = i} inj val _)   _ = inj i val

childSt : ∀ {I} {X : I → I → Set₁} {i j} (x : StateOp X i j) (p : PosSt x) → X (ixSt x p) j
childSt (get _ k)   (lift a) = k a
childSt (put _ _ k) _        = k

fmap-idSt : ∀ {I} {X : I → I → Set₁} {i j} (x : StateOp X i j)
          → fmapSt {X = X} {Y = X} {j = j} {j' = j} (λ v → v) x ≡ x
fmap-idSt (get _ k)   = refl
fmap-idSt (put _ _ k) = refl

fmap-∘St : ∀ {I} {X Y Z : I → I → Set₁} {j j' j''}
           (g : ∀ {i} → Y i j' → Z i j'')
           (f : ∀ {i} → X i j → Y i j')
           {i} (x : StateOp X i j)
         → fmapSt {X = Y} {Y = Z} {j = j'} {j' = j''} g
             (fmapSt {X = X} {Y = Y} {j = j} {j' = j'} f x)
           ≡ fmapSt {X = X} {Y = Z} {j = j} {j' = j''} (λ {a} v → g (f v)) x
fmap-∘St g f (get _ k)  = refl
fmap-∘St g f (put _ _ k) = refl

fmap-congSt : ∀ {I} {X Y : I → I → Set₁} {j j'}
              (h₁ h₂ : ∀ {i} → X i j → Y i j')
              {i} (x : StateOp X i j)
            → (∀ p → h₁ (childSt x p) ≡ h₂ (childSt x p))
            → fmapSt {X = X} {Y = Y} {j = j} {j' = j'} h₁ x
              ≡ fmapSt {X = X} {Y = Y} {j = j} {j' = j'} h₂ x
fmap-congSt h₁ h₂ (get proj k)    c = cong (get proj) (funext (λ a → c (lift a)))
fmap-congSt h₁ h₂ (put inj val k) c = cong (put inj val) (c (lift tt))

lawfulState : ∀ {I} → Lawful (StateOp {I})
lawfulState = record
  { Pos = PosSt ; 
  ix = ixSt 
  ; child = childSt
  ; fmap-id = fmap-idSt 
  ; fmap-∘ = fmap-∘St 
  ; fmap-cong-child = fmap-congSt }