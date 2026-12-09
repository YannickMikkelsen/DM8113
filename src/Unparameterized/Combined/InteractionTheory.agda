module Unparameterized.Combined.InteractionTheory (S : Set) (A : Set₁) where

open import Data.String using (String)
open import Data.Unit   using (⊤)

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

module Interactions (X : Set) (Y V : Set₁) where
  -- catch-op, throw-op, end-op for each operation
  module IGet                 = Inter S      oGet         nGet         X Y V
  module IPut    (s : S)      = Inter ⊤      (oPut s)     (nPut s)     X Y V
  module IFopen  (p : String) = Inter ⊤      (oFopen p)   (nFopen p)   X Y V
  module IFread               = Inter String oFread       nFread       X Y V
  module IFwrite (s : String) = Inter ⊤      (oFwrite s)  (nFwrite s)  X Y V
  module IFclose              = Inter ⊤      oFclose      nFclose      X Y V

data InterAx : Theory Full where
  ax-catch-get    : (X : Set) (Y V : Set₁)              → InterAx (Interactions.IGet.catch-op X Y V)
  ax-throw-get    : (X : Set) (Y V : Set₁)              → InterAx (Interactions.IGet.throw-op X Y V)
  ax-end-get      : (X : Set) (Y V : Set₁)              → InterAx (Interactions.IGet.end-op X Y V)

  ax-catch-put    : (s : S) (X : Set) (Y V : Set₁)      → InterAx (Interactions.IPut.catch-op X Y V s)
  ax-throw-put    : (s : S) (X : Set) (Y V : Set₁)      → InterAx (Interactions.IPut.throw-op X Y V s)
  ax-end-put      : (s : S) (X : Set) (Y V : Set₁)      → InterAx (Interactions.IPut.end-op X Y V s)

  ax-catch-fopen  : (p : String) (X : Set) (Y V : Set₁) → InterAx (Interactions.IFopen.catch-op X Y V p)
  ax-throw-fopen  : (p : String) (X : Set) (Y V : Set₁) → InterAx (Interactions.IFopen.throw-op X Y V p)
  ax-end-fopen    : (p : String) (X : Set) (Y V : Set₁) → InterAx (Interactions.IFopen.end-op X Y V p)

  ax-catch-fread  : (X : Set) (Y V : Set₁)              → InterAx (Interactions.IFread.catch-op X Y V)
  ax-throw-fread  : (X : Set) (Y V : Set₁)              → InterAx (Interactions.IFread.throw-op X Y V)
  ax-end-fread    : (X : Set) (Y V : Set₁)              → InterAx (Interactions.IFread.end-op X Y V)

  ax-catch-fwrite : (s : String) (X : Set) (Y V : Set₁) → InterAx (Interactions.IFwrite.catch-op X Y V s)
  ax-throw-fwrite : (s : String) (X : Set) (Y V : Set₁) → InterAx (Interactions.IFwrite.throw-op X Y V s)
  ax-end-fwrite   : (s : String) (X : Set) (Y V : Set₁) → InterAx (Interactions.IFwrite.end-op X Y V s)

  ax-catch-fclose : (X : Set) (Y V : Set₁)              → InterAx (Interactions.IFclose.catch-op X Y V)
  ax-throw-fclose : (X : Set) (Y V : Set₁)              → InterAx (Interactions.IFclose.throw-op X Y V)
  ax-end-fclose   : (X : Set) (Y V : Set₁)              → InterAx (Interactions.IFclose.end-op X Y V)

interModel : Models InterAx {C = Continuation} algD
interModel _ (ax-catch-get X Y V)        = Interactions.IGet.catch-op-ok X Y V
interModel _ (ax-throw-get X Y V)        = Interactions.IGet.throw-op-ok X Y V
interModel _ (ax-end-get X Y V)          = Interactions.IGet.end-op-ok X Y V

interModel _ (ax-catch-put s X Y V)      = Interactions.IPut.catch-op-ok X Y V s
interModel _ (ax-throw-put s X Y V)      = Interactions.IPut.throw-op-ok X Y V s
interModel _ (ax-end-put s X Y V)        = Interactions.IPut.end-op-ok X Y V s

interModel _ (ax-catch-fopen p X Y V)    = Interactions.IFopen.catch-op-ok X Y V p
interModel _ (ax-throw-fopen p X Y V)    = Interactions.IFopen.throw-op-ok X Y V p
interModel _ (ax-end-fopen p X Y V)      = Interactions.IFopen.end-op-ok X Y V p

interModel _ (ax-catch-fread X Y V)      = Interactions.IFread.catch-op-ok X Y V
interModel _ (ax-throw-fread X Y V)      = Interactions.IFread.throw-op-ok X Y V
interModel _ (ax-end-fread X Y V)        = Interactions.IFread.end-op-ok X Y V

interModel _ (ax-catch-fwrite s X Y V)   = Interactions.IFwrite.catch-op-ok X Y V s
interModel _ (ax-throw-fwrite s X Y V)   = Interactions.IFwrite.throw-op-ok X Y V s
interModel _ (ax-end-fwrite s X Y V)     = Interactions.IFwrite.end-op-ok X Y V s

interModel _ (ax-catch-fclose X Y V)     = Interactions.IFclose.catch-op-ok X Y V
interModel _ (ax-throw-fclose X Y V)     = Interactions.IFclose.throw-op-ok X Y V
interModel _ (ax-end-fclose X Y V)       = Interactions.IFclose.end-op-ok X Y V