module Unparameterized.Combined.TensorLaws (S : Set) (A : Set₁) where

open import Data.Unit    using (⊤; tt)
open import Data.String  using (String)
open import Level      using (lift; lower)
open import Relation.Binary.PropositionalEquality using (refl)

open import Unparameterized.Core.Free
open import Unparameterized.Effects.State
open import Unparameterized.Effects.File
open import Unparameterized.Effects.Exception
open import Unparameterized.Core.EquationalTheory
open import Unparameterized.Combined.Algebra S A

open Functor ⦃...⦄

-- Tensor laws: state operations commute with file operations.
-- The hypothesis commD holds by refl in all 8 cases.

module TensorLaws where
  module GetFopen  (p : String) = G.Comm S ⊤ oGet nGet (oFopen p)  (nFopen p)  (λ u → refl)
  module GetFread               = G.Comm S String oGet nGet oFread  nFread      (λ u → refl)
  module GetFwrite (s : String) = G.Comm S ⊤ oGet nGet (oFwrite s) (nFwrite s) (λ u → refl)
  module GetFclose              = G.Comm S ⊤ oGet nGet oFclose      nFclose     (λ u → refl)

  module PutFopen  (s : S) (p : String) = G.Comm ⊤ ⊤ (oPut s) (nPut s) (oFopen p)  (nFopen p)  (λ u → refl)
  module PutFread  (s : S)              = G.Comm ⊤ String (oPut s) (nPut s) oFread  nFread      (λ u → refl)
  module PutFwrite (s : S) (t : String) = G.Comm ⊤ ⊤ (oPut s) (nPut s) (oFwrite t) (nFwrite t) (λ u → refl)
  module PutFclose (s : S)              = G.Comm ⊤ ⊤ (oPut s) (nPut s) oFclose      nFclose     (λ u → refl)

data CommSF : Theory Full where
  ax-get-fopen  : ∀ p     → CommSF (liftΓ (TensorLaws.GetFopen.eqComm p))
  ax-get-fread  :           CommSF (liftΓ TensorLaws.GetFread.eqComm)
  ax-get-fwrite : ∀ s     → CommSF (liftΓ (TensorLaws.GetFwrite.eqComm s))
  ax-get-fclose :           CommSF (liftΓ TensorLaws.GetFclose.eqComm)
  ax-put-fopen  : ∀ s p   → CommSF (liftΓ (TensorLaws.PutFopen.eqComm s p))
  ax-put-fread  : ∀ s     → CommSF (liftΓ (TensorLaws.PutFread.eqComm s))
  ax-put-fwrite : ∀ s t   → CommSF (liftΓ (TensorLaws.PutFwrite.eqComm s t))
  ax-put-fclose : ∀ s     → CommSF (liftΓ (TensorLaws.PutFclose.eqComm s))

commSFModel : Models CommSF {C = C} algD
commSFModel _ (ax-get-fopen p)    = λ ρ t → TensorLaws.GetFopen.eqComm-ok p ρ (lower t)
commSFModel _ ax-get-fread        = λ ρ t → TensorLaws.GetFread.eqComm-ok ρ (lower t)
commSFModel _ (ax-get-fwrite s)   = λ ρ t → TensorLaws.GetFwrite.eqComm-ok s ρ (lower t)
commSFModel _ ax-get-fclose       = λ ρ t → TensorLaws.GetFclose.eqComm-ok ρ (lower t)
commSFModel _ (ax-put-fopen s p)  = λ ρ t → TensorLaws.PutFopen.eqComm-ok s p ρ (lower t)
commSFModel _ (ax-put-fread s)    = λ ρ t → TensorLaws.PutFread.eqComm-ok s ρ (lower t)
commSFModel _ (ax-put-fwrite s u) = λ ρ t → TensorLaws.PutFwrite.eqComm-ok s u ρ (lower t)
commSFModel _ (ax-put-fclose s)   = λ ρ t → TensorLaws.PutFclose.eqComm-ok s ρ (lower t)