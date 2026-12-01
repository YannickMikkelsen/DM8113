module Unparameterized.Combined.StateLaws (S : Set) (A : Set₁) where

open import Data.Unit    using (⊤; tt)
open import Data.Product using (_×_; _,_)
open import Level      using (lower)
open import Relation.Binary.PropositionalEquality using (refl)

open import Unparameterized.Core.Free
open import Unparameterized.Effects.State
open import Unparameterized.Effects.File
open import Unparameterized.Effects.Exception
open import Unparameterized.Core.EquationalTheory
open import Unparameterized.Combined.Algebra S A

-- Variabler bundet i state-fortsættelsen
data StateVars : Set₁ where
  unitVal  : StateVars
  stateVal : S → StateVars
  pairVal  : S → S → StateVars

-- State-ligninger
eqGQ : Equation Full ⊤ StateVars
eqGQ = (λ _ → op (i₂ (i₁ (get (λ _ → pure unitVal))))) ≐ (λ _ → pure unitVal)

eqPG : Equation Full S StateVars
eqPG = (λ s → op (i₂ (i₁ (put s (op (i₂ (i₁ (get (λ s' → pure (stateVal s'))))))))))
       ≐ (λ s → op (i₂ (i₁ (put s (pure (stateVal s))))))

eqGP : Equation Full ⊤ StateVars
eqGP = (λ _ → op (i₂ (i₁ (get (λ s → op (i₂ (i₁ (put s (pure unitVal))))))))) ≐ (λ _ → pure unitVal)

eqGG : Equation Full ⊤ StateVars
eqGG = (λ _ → op (i₂ (i₁ (get (λ s → op (i₂ (i₁ (get (λ s' → pure (pairVal s s'))))))))))
       ≐ (λ _ → op (i₂ (i₁ (get (λ s → pure (pairVal s s))))))

eqPP : Equation Full (S × S) StateVars
eqPP = (λ{ (s1 , s2) → op (i₂ (i₁ (put s1 (op (i₂ (i₁ (put s2 (pure unitVal)))))))) })
       ≐ (λ{ (_ , s2) → op (i₂ (i₁ (put s2 (pure unitVal)))) })

-- Soundness-beviser for state-ligninger
eqGQ-ok : respects {C = Continuation} algD eqGQ
eqGQ-ok ρ tt = refl

eqPG-ok : respects {C = Continuation} algD eqPG
eqPG-ok ρ s = refl

eqGP-ok : respects {C = Continuation} algD eqGP
eqGP-ok ρ tt = refl

eqGG-ok : respects {C = Continuation} algD eqGG
eqGG-ok ρ tt = refl

eqPP-ok : respects {C = Continuation} algD eqPP
eqPP-ok ρ (s1 , s2) = refl

-- State-teori og modelbevis
data StateAx : Theory Full where
  ax-gq : StateAx (liftΓ eqGQ)
  ax-pg : StateAx (liftΓ eqPG)
  ax-gp : StateAx (liftΓ eqGP)
  ax-gg : StateAx (liftΓ eqGG)
  ax-pp : StateAx (liftΓ eqPP)

stateModel : Models StateAx {C = Continuation} algD
stateModel _ ax-gq = λ ρ t → eqGQ-ok ρ (lower t)
stateModel _ ax-pg = λ ρ t → eqPG-ok ρ (lower t)
stateModel _ ax-gp = λ ρ t → eqGP-ok ρ (lower t)
stateModel _ ax-gg = λ ρ t → eqGG-ok ρ (lower t)
stateModel _ ax-pp = λ ρ t → eqPP-ok ρ (lower t)