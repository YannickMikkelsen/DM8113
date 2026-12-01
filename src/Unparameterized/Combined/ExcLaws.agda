module Unparameterized.Combined.ExcLaws (S : Set) (A : Set₁) where

open import Data.String using (String)
open import Level     using (lower)
open import Data.Unit using (⊤)

open import Unparameterized.Core.Free
open import Unparameterized.Effects.State
open import Unparameterized.Effects.File
open import Unparameterized.Effects.Exception
open import Unparameterized.Core.EquationalTheory
open import Unparameterized.Combined.Algebra S A

open Functor ⦃...⦄

-- Exception laws eq1-eq9 against the combined algebra

module ExcLaws (X : Set) (Y V : Set₁) where

  eq1-ok : respects {C = Continuation} algD (G.eq1 X)
  eq1-ok = G.eq1-ok X

  eq2-ok : respects {C = Continuation} algD (G.eq2 X)
  eq2-ok = G.eq2-ok X

  eq-end-through-ok : ∀ X W → respects {C = Continuation} algD (G.eq-end-through X W)
  eq-end-through-ok = G.eq-end-through-ok

  -- eq3 (requires WF), eq4, eq5, eq6
  open G.Bind X Y V public

  -- eq7-eq9 for each operation
  module IGet                 = G.Inter S      oGet         nGet         X Y V
  module IPut    (s : S)      = G.Inter ⊤      (oPut s)     (nPut s)     X Y V
  module IFopen  (p : String) = G.Inter ⊤      (oFopen p)   (nFopen p)   X Y V
  module IFread               = G.Inter String oFread       nFread       X Y V
  module IFwrite (s : String) = G.Inter ⊤      (oFwrite s)  (nFwrite s)  X Y V
  module IFclose              = G.Inter ⊤      oFclose      nFclose      X Y V

data ExcAx : Theory Full where
  ax-catch-end   : ∀ X       → ExcAx (liftΓ (G.eq1 X))
  ax-catch-throw : ∀ X       → ExcAx (liftΓ (G.eq2 X))
  ax-end-through : ∀ X W     → ExcAx (G.eq-end-through X W)
  ax-catch-bind  : ∀ X Y V   → ExcAx (G.Bind.eq3 X Y V)
  ax-bind-end    : ∀ X Y V   → ExcAx (G.Bind.eq4 X Y V)
  ax-throw-bind  : ∀ X Y V   → ExcAx (G.Bind.eq5 X Y V)
  ax-catch-distr : ∀ X Y V   → ExcAx (G.Bind.eq6 X Y V)

  -- catch/throw/end against any state or file operation
  ax-catch-get    : ∀ X Y V     → ExcAx (liftΓ (ExcLaws.IGet.eq7 X Y V))
  ax-throw-get    : ∀ X Y V     → ExcAx (ExcLaws.IGet.eq8 X Y V)
  ax-end-get      : ∀ X Y V     → ExcAx (ExcLaws.IGet.eq9 X Y V)
  ax-catch-put    : ∀ X Y V s   → ExcAx (liftΓ (ExcLaws.IPut.eq7 X Y V s))
  ax-throw-put    : ∀ X Y V s   → ExcAx (ExcLaws.IPut.eq8 X Y V s)
  ax-end-put      : ∀ X Y V s   → ExcAx (ExcLaws.IPut.eq9 X Y V s)
  ax-catch-fopen  : ∀ X Y V p   → ExcAx (liftΓ (ExcLaws.IFopen.eq7 X Y V p))
  ax-throw-fopen  : ∀ X Y V p   → ExcAx (ExcLaws.IFopen.eq8 X Y V p)
  ax-end-fopen    : ∀ X Y V p   → ExcAx (ExcLaws.IFopen.eq9 X Y V p)
  ax-catch-fread  : ∀ X Y V     → ExcAx (liftΓ (ExcLaws.IFread.eq7 X Y V))
  ax-throw-fread  : ∀ X Y V     → ExcAx (ExcLaws.IFread.eq8 X Y V)
  ax-end-fread    : ∀ X Y V     → ExcAx (ExcLaws.IFread.eq9 X Y V)
  ax-catch-fwrite : ∀ X Y V s   → ExcAx (liftΓ (ExcLaws.IFwrite.eq7 X Y V s))
  ax-throw-fwrite : ∀ X Y V s   → ExcAx (ExcLaws.IFwrite.eq8 X Y V s)
  ax-end-fwrite   : ∀ X Y V s   → ExcAx (ExcLaws.IFwrite.eq9 X Y V s)
  ax-catch-fclose : ∀ X Y V     → ExcAx (liftΓ (ExcLaws.IFclose.eq7 X Y V))
  ax-throw-fclose : ∀ X Y V     → ExcAx (ExcLaws.IFclose.eq8 X Y V)
  ax-end-fclose   : ∀ X Y V     → ExcAx (ExcLaws.IFclose.eq9 X Y V)

excModel : Models ExcAx {C = Continuation} algD
excModel _ (ax-catch-end X)          = λ ρ t → G.eq1-ok X ρ (lower t)
excModel _ (ax-catch-throw X)        = λ ρ t → G.eq2-ok X ρ (lower t)
excModel _ (ax-end-through X W)      = G.eq-end-through-ok X W
excModel _ (ax-catch-bind X Y V)     = G.Bind.eq3-ok X Y V
excModel _ (ax-bind-end X Y V)       = G.Bind.eq4-ok X Y V
excModel _ (ax-throw-bind X Y V)     = G.Bind.eq5-ok X Y V
excModel _ (ax-catch-distr X Y V)    = G.Bind.eq6-ok X Y V
excModel _ (ax-catch-get X Y V)      = λ ρ t → ExcLaws.IGet.eq7-ok X Y V ρ (lower t)
excModel _ (ax-throw-get X Y V)      = ExcLaws.IGet.eq8-ok X Y V
excModel _ (ax-end-get X Y V)        = ExcLaws.IGet.eq9-ok X Y V
excModel _ (ax-catch-put X Y V s)    = λ ρ t → ExcLaws.IPut.eq7-ok X Y V s ρ (lower t)
excModel _ (ax-throw-put X Y V s)    = ExcLaws.IPut.eq8-ok X Y V s
excModel _ (ax-end-put X Y V s)      = ExcLaws.IPut.eq9-ok X Y V s
excModel _ (ax-catch-fopen X Y V p)  = λ ρ t → ExcLaws.IFopen.eq7-ok X Y V p ρ (lower t)
excModel _ (ax-throw-fopen X Y V p)  = ExcLaws.IFopen.eq8-ok X Y V p
excModel _ (ax-end-fopen X Y V p)    = ExcLaws.IFopen.eq9-ok X Y V p
excModel _ (ax-catch-fread X Y V)    = λ ρ t → ExcLaws.IFread.eq7-ok X Y V ρ (lower t)
excModel _ (ax-throw-fread X Y V)    = ExcLaws.IFread.eq8-ok X Y V
excModel _ (ax-end-fread X Y V)      = ExcLaws.IFread.eq9-ok X Y V
excModel _ (ax-catch-fwrite X Y V s) = λ ρ t → ExcLaws.IFwrite.eq7-ok X Y V s ρ (lower t)
excModel _ (ax-throw-fwrite X Y V s) = ExcLaws.IFwrite.eq8-ok X Y V s
excModel _ (ax-end-fwrite X Y V s)   = ExcLaws.IFwrite.eq9-ok X Y V s
excModel _ (ax-catch-fclose X Y V)   = λ ρ t → ExcLaws.IFclose.eq7-ok X Y V ρ (lower t)
excModel _ (ax-throw-fclose X Y V)   = ExcLaws.IFclose.eq8-ok X Y V
excModel _ (ax-end-fclose X Y V)     = ExcLaws.IFclose.eq9-ok X Y V