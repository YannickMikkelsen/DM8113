module Unparameterized.Combined.FileLaws (S : Set) (A : Set₁) where

open import Data.Unit    using (⊤; tt)
open import Data.String  using (String)
open import Data.Product using (_×_; _,_)
open import Level      using (lower)
open import Relation.Binary.PropositionalEquality using (refl)

open import Unparameterized.Core.Free
open import Unparameterized.Effects.State
open import Unparameterized.Effects.File
open import Unparameterized.Effects.Exception
open import Unparameterized.Core.EquationalTheory
open import Unparameterized.Combined.Algebra S A



-- Variabler bundet i fil-fortsættelsen
data FileVars : Set₁ where
  unitVal     : FileVars
  readContent : String → FileVars
  readPair    : String → String → FileVars

-- Fil-love

-- fopen p ; fclose ≡ pure (for alle stier)
eq-open-close : Equation Full String FileVars
eq-open-close = (λ path → op (i₂ (i₂ (fopen path (op (i₂ (i₂ (fclose (pure unitVal)))))))))
                ≐ (λ _ → pure unitVal)

eq-open-close-ok : respects {C = Continuation} algD eq-open-close
eq-open-close-ok ρ path = refl

-- write s1 ; write s2 ≡ write s2
eq-write-write : Equation Full (String × String) FileVars
eq-write-write = (λ{ (s1 , s2) → op (i₂ (i₂ (fwrite s1 (op (i₂ (i₂ (fwrite s2 (pure unitVal)))))))) })
                 ≐ (λ{ (_ , s2) → op (i₂ (i₂ (fwrite s2 (pure unitVal)))) })

eq-write-write-ok : respects {C = Continuation} algD eq-write-write
eq-write-write-ok ρ (s1 , s2) = refl

-- write s ; read ≡ write s ; pure s
eq-write-read : Equation Full String FileVars
eq-write-read = (λ s → op (i₂ (i₂ (fwrite s (op (i₂ (i₂ (fread (λ r → pure (readContent r))))))))))
                ≐ (λ s → op (i₂ (i₂ (fwrite s (pure (readContent s))))))

eq-write-read-ok : respects {C = Continuation} algD eq-write-read
eq-write-read-ok ρ s = refl

-- read ; t ≡ t
eq-read-ignore : Equation Full ⊤ FileVars
eq-read-ignore = (λ _ → op (i₂ (i₂ (fread (λ _ → pure unitVal)))))
                 ≐ (λ _ → pure unitVal)

eq-read-ignore-ok : respects {C = Continuation} algD eq-read-ignore
eq-read-ignore-ok ρ tt = refl

-- read >>= write ≡ pure ()
eq-read-write : Equation Full ⊤ FileVars
eq-read-write = (λ _ → op (i₂ (i₂ (fread (λ s → op (i₂ (i₂ (fwrite s (pure unitVal)))))))))
                ≐ (λ _ → pure unitVal)

eq-read-write-ok : respects {C = Continuation} algD eq-read-write
eq-read-write-ok ρ tt = refl

-- read >>= λ s. read >>= f s ≡ read >>= λ s. f s s
eq-read-read : Equation Full ⊤ FileVars
eq-read-read = (λ _ → op (i₂ (i₂ (fread (λ s → op (i₂ (i₂ (fread (λ s' → pure (readPair s s'))))))))))
               ≐ (λ _ → op (i₂ (i₂ (fread (λ s → pure (readPair s s))))))

eq-read-read-ok : respects {C = Continuation} algD eq-read-read
eq-read-read-ok ρ tt = refl

-- Fil-teori og modelbevis
data FileAx : Theory Full where
  ax-open-close  : FileAx (liftΓ eq-open-close)
  ax-write-write : FileAx (liftΓ eq-write-write)
  ax-write-read  : FileAx (liftΓ eq-write-read)
  ax-read-ignore : FileAx (liftΓ eq-read-ignore)
  ax-read-write  : FileAx (liftΓ eq-read-write)
  ax-read-read   : FileAx (liftΓ eq-read-read)

fileModel : Models FileAx {C = Continuation} algD
fileModel _ ax-open-close  = λ ρ t → eq-open-close-ok ρ (lower t)
fileModel _ ax-write-write = λ ρ t → eq-write-write-ok ρ (lower t)
fileModel _ ax-write-read  = λ ρ t → eq-write-read-ok ρ (lower t)
fileModel _ ax-read-ignore = λ ρ t → eq-read-ignore-ok ρ (lower t)
fileModel _ ax-read-write  = λ ρ t → eq-read-write-ok ρ (lower t)
fileModel _ ax-read-read   = λ ρ t → eq-read-read-ok ρ (lower t)