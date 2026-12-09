module Unparameterized.Combined.TensorLaws (S : Set) (A : Set₁) where

open import Data.Unit   using (⊤)
open import Data.String using (String)
open import Relation.Binary.PropositionalEquality using (refl)

open import Unparameterized.Core.Free
open import Unparameterized.Core.Lawful
open import Unparameterized.Effects.State
open import Unparameterized.Effects.File
open import Unparameterized.Effects.Exception
open import Unparameterized.Core.EquationalTheory
open import Unparameterized.Combined.Algebra S A
open import Unparameterized.Combined.ExceptionLaws S A

open Functor ⦃...⦄
open ExcLaws StateFileSig lawfulSg FileCarrier αD

-- Tensor laws: state operations commute with file operations.
-- The hypothesis commD holds by refl in all 8 cases.

module TensorLaws where
  module GetFopen  (p : String)         = Comm S ⊤      oGet      nGet      (oFopen p)  (nFopen p)  (λ u → refl)
  module GetFread                       = Comm S String oGet      nGet      oFread      nFread      (λ u → refl)
  module GetFwrite (s : String)         = Comm S ⊤      oGet      nGet      (oFwrite s) (nFwrite s) (λ u → refl)
  module GetFclose                      = Comm S ⊤      oGet      nGet      oFclose     nFclose     (λ u → refl)

  module PutFopen  (s : S) (p : String) = Comm ⊤ ⊤      (oPut s)  (nPut s)  (oFopen p)  (nFopen p)  (λ u → refl)
  module PutFread  (s : S)              = Comm ⊤ String (oPut s)  (nPut s)  oFread      nFread      (λ u → refl)
  module PutFwrite (s : S) (t : String) = Comm ⊤ ⊤      (oPut s)  (nPut s)  (oFwrite t) (nFwrite t) (λ u → refl)
  module PutFclose (s : S)              = Comm ⊤ ⊤      (oPut s)  (nPut s)  oFclose     nFclose     (λ u → refl)

data CommSF : Theory Full where
  ax-get-fopen  : ∀ p     → CommSF (TensorLaws.GetFopen.comm p)
  ax-get-fread  :           CommSF TensorLaws.GetFread.comm
  ax-get-fwrite : ∀ s     → CommSF (TensorLaws.GetFwrite.comm s)
  ax-get-fclose :           CommSF TensorLaws.GetFclose.comm
  ax-put-fopen  : ∀ s p   → CommSF (TensorLaws.PutFopen.comm s p)
  ax-put-fread  : ∀ s     → CommSF (TensorLaws.PutFread.comm s)
  ax-put-fwrite : ∀ s t   → CommSF (TensorLaws.PutFwrite.comm s t)
  ax-put-fclose : ∀ s     → CommSF (TensorLaws.PutFclose.comm s)

commSFModel : Models CommSF {C = Continuation} algD
commSFModel _ (ax-get-fopen p)    = TensorLaws.GetFopen.comm-ok p
commSFModel _ ax-get-fread        = TensorLaws.GetFread.comm-ok
commSFModel _ (ax-get-fwrite s)   = TensorLaws.GetFwrite.comm-ok s
commSFModel _ ax-get-fclose       = TensorLaws.GetFclose.comm-ok
commSFModel _ (ax-put-fopen s p)  = TensorLaws.PutFopen.comm-ok s p
commSFModel _ (ax-put-fread s)    = TensorLaws.PutFread.comm-ok s
commSFModel _ (ax-put-fwrite s t) = TensorLaws.PutFwrite.comm-ok s t
commSFModel _ (ax-put-fclose s)   = TensorLaws.PutFclose.comm-ok s