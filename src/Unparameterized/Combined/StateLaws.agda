module Unparameterized.Combined.StateLaws (S : Set) (A : Set₁) where

open import Data.Unit    using (⊤; tt)
open import Data.Product using (_×_; _,_)
open import Level      using (lift; lower)
open import Relation.Binary.PropositionalEquality using (refl)


open import Unparameterized.Core.Free
open import Unparameterized.Effects.State
open import Unparameterized.Effects.File
open import Unparameterized.Core.EquationalTheory
open import Unparameterized.Combined.Algebra S A

-- State variable type
data SVar : Set₁ where
  tv  : SVar
  kv  : S → SVar
  kv2 : S → S → SVar

-- State equations
eqGQ : Equation Full ⊤ SVar
eqGQ = (λ _ → op (i₂ (i₁ (get (λ _ → pure tv))))) ≐ (λ _ → pure tv)

eqPG : Equation Full S SVar
eqPG = (λ s → op (i₂ (i₁ (put s (op (i₂ (i₁ (get (λ s' → pure (kv s'))))))))))
       ≐ (λ s → op (i₂ (i₁ (put s (pure (kv s))))))

eqGP : Equation Full ⊤ SVar
eqGP = (λ _ → op (i₂ (i₁ (get (λ s → op (i₂ (i₁ (put s (pure tv))))))))) ≐ (λ _ → pure tv)

eqGG : Equation Full ⊤ SVar
eqGG = (λ _ → op (i₂ (i₁ (get (λ s → op (i₂ (i₁ (get (λ s' → pure (kv2 s s'))))))))))
       ≐ (λ _ → op (i₂ (i₁ (get (λ s → pure (kv2 s s))))))

eqPP : Equation Full (S × S) SVar
eqPP = (λ{ (s1 , s2) → op (i₂ (i₁ (put s1 (op (i₂ (i₁ (put s2 (pure tv)))))))) })
       ≐ (λ{ (_ , s2) → op (i₂ (i₁ (put s2 (pure tv)))) })

-- Soundness proofs for state equations
eqGQ-ok : respects {C = C} algD eqGQ
eqGQ-ok ρ tt = refl

eqPG-ok : respects {C = C} algD eqPG
eqPG-ok ρ s = refl

eqGP-ok : respects {C = C} algD eqGP
eqGP-ok ρ tt = refl

eqGG-ok : respects {C = C} algD eqGG
eqGG-ok ρ tt = refl

eqPP-ok : respects {C = C} algD eqPP
eqPP-ok ρ (s1 , s2) = refl

-- State theory and model proof
data StateAx : Theory Full where
  ax-gq : StateAx (liftΓ eqGQ)
  ax-pg : StateAx (liftΓ eqPG)
  ax-gp : StateAx (liftΓ eqGP)
  ax-gg : StateAx (liftΓ eqGG)
  ax-pp : StateAx (liftΓ eqPP)

stateModel : Models StateAx {C = C} algD
stateModel _ ax-gq = λ ρ t → eqGQ-ok ρ (lower t)
stateModel _ ax-pg = λ ρ t → eqPG-ok ρ (lower t)
stateModel _ ax-gp = λ ρ t → eqGP-ok ρ (lower t)
stateModel _ ax-gg = λ ρ t → eqGG-ok ρ (lower t)
stateModel _ ax-pp = λ ρ t → eqPP-ok ρ (lower t)