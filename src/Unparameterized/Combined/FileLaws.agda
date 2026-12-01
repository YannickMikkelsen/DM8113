module Unparameterized.Combined.FileLaws (S : Set) (A : Set₁) where

open import Data.Unit    using (⊤; tt)
open import Data.String  using (String)
open import Data.Product using (_×_; _,_)
open import Level      using (lift; lower)
open import Relation.Binary.PropositionalEquality using (refl)

open import Unparameterized.Core.Free
open import Unparameterized.Effects.State
open import Unparameterized.Effects.File
open import Unparameterized.Core.EquationalTheory
open import Unparameterized.Combined.Algebra S A

open Functor ⦃...⦄

-- File variable type
data FV : Set₁ where
  tv  : FV
  kr  : String → FV
  kr2 : String → String → FV

-- File laws

-- fopen p ; fclose ≡ pure    (for all paths)
eq-open-close : Equation Full String FV
eq-open-close = (λ f → op (i₂ (i₂ (fopen f (op (i₂ (i₂ (fclose (pure tv)))))))))
                ≐ (λ f → pure tv)

eq-open-close-ok : respects {C = C} algD eq-open-close
eq-open-close-ok ρ p = refl

-- write s1 ; write s2 ≡ write s2
eq-write-write : Equation Full (String × String) FV
eq-write-write = (λ{ (s1 , s2) → op (i₂ (i₂ (fwrite s1 (op (i₂ (i₂ (fwrite s2 (pure tv)))))))) })
                 ≐ (λ{ (_ , s2) → op (i₂ (i₂ (fwrite s2 (pure tv)))) })

eq-write-write-ok : respects {C = C} algD eq-write-write
eq-write-write-ok ρ (s1 , s2) = refl

-- write s ; read ≡ write s ; pure s
eq-write-read : Equation Full String FV
eq-write-read = (λ s → op (i₂ (i₂ (fwrite s (op (i₂ (i₂ (fread (λ r → pure (kr r))))))))))
                ≐ (λ s → op (i₂ (i₂ (fwrite s (pure (kr s))))))

eq-write-read-ok : respects {C = C} algD eq-write-read
eq-write-read-ok ρ s = refl

-- read ; t ≡ t
eq-read-ignore : Equation Full ⊤ FV
eq-read-ignore = (λ _ → op (i₂ (i₂ (fread (λ _ → pure tv)))))
                 ≐ (λ _ → pure tv)

eq-read-ignore-ok : respects {C = C} algD eq-read-ignore
eq-read-ignore-ok ρ tt = refl

-- read >>= write ≡ pure ()
eq-read-write : Equation Full ⊤ FV
eq-read-write = (λ _ → op (i₂ (i₂ (fread (λ s → op (i₂ (i₂ (fwrite s (pure tv)))))))))
                ≐ (λ _ → pure tv)

eq-read-write-ok : respects {C = C} algD eq-read-write
eq-read-write-ok ρ tt = refl

-- read >>= λ s. read >>= f s ≡ read >>= λ s. f s s
eq-read-read : Equation Full ⊤ FV
eq-read-read = (λ _ → op (i₂ (i₂ (fread (λ s → op (i₂ (i₂ (fread (λ s' → pure (kr2 s s'))))))))))
               ≐ (λ _ → op (i₂ (i₂ (fread (λ s → pure (kr2 s s))))))

eq-read-read-ok : respects {C = C} algD eq-read-read
eq-read-read-ok ρ tt = refl

-- File theory and model proof
data FileAx : Theory Full where
  ax-open-close  : FileAx (liftΓ eq-open-close)
  ax-write-write : FileAx (liftΓ eq-write-write)
  ax-write-read  : FileAx (liftΓ eq-write-read)
  ax-read-ignore : FileAx (liftΓ eq-read-ignore)
  ax-read-write  : FileAx (liftΓ eq-read-write)
  ax-read-read   : FileAx (liftΓ eq-read-read)

fileModel : Models FileAx {C = C} algD
fileModel _ ax-open-close  = λ ρ t → eq-open-close-ok ρ (lower t)
fileModel _ ax-write-write = λ ρ t → eq-write-write-ok ρ (lower t)
fileModel _ ax-write-read  = λ ρ t → eq-write-read-ok ρ (lower t)
fileModel _ ax-read-ignore = λ ρ t → eq-read-ignore-ok ρ (lower t)
fileModel _ ax-read-write  = λ ρ t → eq-read-write-ok ρ (lower t)
fileModel _ ax-read-read   = λ ρ t → eq-read-read-ok ρ (lower t)