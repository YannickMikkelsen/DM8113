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
eqQetQuit : Equation Full ⊤ StateVars
eqQetQuit = (λ _ → op (i₂ (i₁ (get (λ _ → pure unitVal))))) ≐ (λ _ → pure unitVal)

eqPutGet : Equation Full S StateVars
eqPutGet = (λ s → op (i₂ (i₁ (put s (op (i₂ (i₁ (get (λ s' → pure (stateVal s'))))))))))
       ≐ (λ s → op (i₂ (i₁ (put s (pure (stateVal s))))))

eqGetPut : Equation Full ⊤ StateVars
eqGetPut = (λ _ → op (i₂ (i₁ (get (λ s → op (i₂ (i₁ (put s (pure unitVal))))))))) ≐ (λ _ → pure unitVal)

eqGetGet : Equation Full ⊤ StateVars
eqGetGet = (λ _ → op (i₂ (i₁ (get (λ s → op (i₂ (i₁ (get (λ s' → pure (pairVal s s'))))))))))
       ≐ (λ _ → op (i₂ (i₁ (get (λ s → pure (pairVal s s))))))

eqPutPut : Equation Full (S × S) StateVars
eqPutPut = (λ{ (s1 , s2) → op (i₂ (i₁ (put s1 (op (i₂ (i₁ (put s2 (pure unitVal)))))))) })
       ≐ (λ{ (_ , s2) → op (i₂ (i₁ (put s2 (pure unitVal)))) })

-- Soundness-beviser for state-ligninger
eqQetQuit-ok : respects {C = Continuation} algD eqQetQuit
eqQetQuit-ok ρ tt = refl

eqPutGet-ok : respects {C = Continuation} algD eqPutGet
eqPutGet-ok ρ s = refl

eqGetPut-ok : respects {C = Continuation} algD eqGetPut
eqGetPut-ok ρ tt = refl

eqGetGet-ok : respects {C = Continuation} algD eqGetGet
eqGetGet-ok ρ tt = refl

eqPutPut-ok : respects {C = Continuation} algD eqPutPut
eqPutPut-ok ρ (s1 , s2) = refl

-- State-teori og modelbevis
data StateAx : Theory Full where
  ax-gq : StateAx (liftΓ eqQetQuit)
  ax-pg : StateAx (liftΓ eqPutGet)
  ax-gp : StateAx (liftΓ eqGetPut)
  ax-gg : StateAx (liftΓ eqGetGet)
  ax-pp : StateAx (liftΓ eqPutPut)

stateModel : Models StateAx {C = Continuation} algD
stateModel _ ax-gq = λ ρ t → eqQetQuit-ok ρ (lower t)
stateModel _ ax-pg = λ ρ t → eqPutGet-ok ρ (lower t)
stateModel _ ax-gp = λ ρ t → eqGetPut-ok ρ (lower t)
stateModel _ ax-gg = λ ρ t → eqGetGet-ok ρ (lower t)
stateModel _ ax-pp = λ ρ t → eqPutPut-ok ρ (lower t)