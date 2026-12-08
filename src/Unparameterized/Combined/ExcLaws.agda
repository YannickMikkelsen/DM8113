module Unparameterized.Combined.ExcLaws (S : Set) (A : Set₁) where

open import Data.String using (String)
open import Data.Unit   using (⊤)
open import Level       using (lower)

open import Unparameterized.Core.Free
open import Unparameterized.Effects.State
open import Unparameterized.Effects.File
open import Unparameterized.Effects.Exception
open import Unparameterized.Core.EquationalTheory
open import Unparameterized.Combined.Algebra S A

open Functor ⦃...⦄

-- Exception laws (core equations and interaction laws) against the combined algebra

module ExcLaws (X : Set) (Y V : Set₁) where

  catch-end-ok : respects {C = Continuation} algD (G.catch-end X)
  catch-end-ok = G.catch-end-ok X

  catch-throw-ok : respects {C = Continuation} algD (G.catch-throw X)
  catch-throw-ok = G.catch-throw-ok X

  end-through-ok : ∀ X W → respects {C = Continuation} algD (G.end-through X W)
  end-through-ok = G.end-through-ok

  -- catch-bind (requires WF), end-bind, throw-bind, catch-distr
  open G.Bind X Y V public

  -- catch-op, throw-op, end-op for each operation
  module IGet                 = G.Inter S      oGet         nGet         X Y V
  module IPut    (s : S)      = G.Inter ⊤      (oPut s)     (nPut s)     X Y V
  module IFopen  (p : String) = G.Inter ⊤      (oFopen p)   (nFopen p)   X Y V
  module IFread               = G.Inter String oFread       nFread       X Y V
  module IFwrite (s : String) = G.Inter ⊤      (oFwrite s)  (nFwrite s)  X Y V
  module IFclose              = G.Inter ⊤      oFclose      nFclose      X Y V

data ExcAx : Theory Full where
  ax-catch-end   : ∀ X       → ExcAx (liftΓ (G.catch-end X))
  ax-catch-throw : ∀ X       → ExcAx (liftΓ (G.catch-throw X))
  ax-end-through : ∀ X W     → ExcAx (G.end-through X W)
  ax-catch-bind  : ∀ X Y V   → ExcAx (G.Bind.catch-bind X Y V)
  ax-end-bind    : ∀ X Y V   → ExcAx (G.Bind.end-bind X Y V)
  ax-throw-bind  : ∀ X Y V   → ExcAx (G.Bind.throw-bind X Y V)
  ax-catch-distr : ∀ X Y V   → ExcAx (G.Bind.catch-distr X Y V)

  -- catch/throw/end against any state or file operation
  ax-catch-get    : ∀ X Y V     → ExcAx (liftΓ (ExcLaws.IGet.catch-op X Y V))
  ax-throw-get    : ∀ X Y V     → ExcAx (ExcLaws.IGet.throw-op X Y V)
  ax-end-get      : ∀ X Y V     → ExcAx (ExcLaws.IGet.end-op X Y V)
  ax-catch-put    : ∀ X Y V s   → ExcAx (liftΓ (ExcLaws.IPut.catch-op X Y V s))
  ax-throw-put    : ∀ X Y V s   → ExcAx (ExcLaws.IPut.throw-op X Y V s)
  ax-end-put      : ∀ X Y V s   → ExcAx (ExcLaws.IPut.end-op X Y V s)
  ax-catch-fopen  : ∀ X Y V p   → ExcAx (liftΓ (ExcLaws.IFopen.catch-op X Y V p))
  ax-throw-fopen  : ∀ X Y V p   → ExcAx (ExcLaws.IFopen.throw-op X Y V p)
  ax-end-fopen    : ∀ X Y V p   → ExcAx (ExcLaws.IFopen.end-op X Y V p)
  ax-catch-fread  : ∀ X Y V     → ExcAx (liftΓ (ExcLaws.IFread.catch-op X Y V))
  ax-throw-fread  : ∀ X Y V     → ExcAx (ExcLaws.IFread.throw-op X Y V)
  ax-end-fread    : ∀ X Y V     → ExcAx (ExcLaws.IFread.end-op X Y V)
  ax-catch-fwrite : ∀ X Y V s   → ExcAx (liftΓ (ExcLaws.IFwrite.catch-op X Y V s))
  ax-throw-fwrite : ∀ X Y V s   → ExcAx (ExcLaws.IFwrite.throw-op X Y V s)
  ax-end-fwrite   : ∀ X Y V s   → ExcAx (ExcLaws.IFwrite.end-op X Y V s)
  ax-catch-fclose : ∀ X Y V     → ExcAx (liftΓ (ExcLaws.IFclose.catch-op X Y V))
  ax-throw-fclose : ∀ X Y V     → ExcAx (ExcLaws.IFclose.throw-op X Y V)
  ax-end-fclose   : ∀ X Y V     → ExcAx (ExcLaws.IFclose.end-op X Y V)

excModel : Models ExcAx {C = Continuation} algD
excModel _ (ax-catch-end X)          = λ ρ t → G.catch-end-ok X ρ (lower t)
excModel _ (ax-catch-throw X)        = λ ρ t → G.catch-throw-ok X ρ (lower t)
excModel _ (ax-end-through X W)      = G.end-through-ok X W
excModel _ (ax-catch-bind X Y V)     = G.Bind.catch-bind-ok X Y V
excModel _ (ax-end-bind X Y V)       = G.Bind.end-bind-ok X Y V
excModel _ (ax-throw-bind X Y V)     = G.Bind.throw-bind-ok X Y V
excModel _ (ax-catch-distr X Y V)    = G.Bind.catch-distr-ok X Y V

excModel _ (ax-catch-get X Y V)      = λ ρ t → ExcLaws.IGet.catch-op-ok X Y V ρ (lower t)
excModel _ (ax-throw-get X Y V)      = ExcLaws.IGet.throw-op-ok X Y V
excModel _ (ax-end-get X Y V)        = ExcLaws.IGet.end-op-ok X Y V
excModel _ (ax-catch-put X Y V s)    = λ ρ t → ExcLaws.IPut.catch-op-ok X Y V s ρ (lower t)
excModel _ (ax-throw-put X Y V s)    = ExcLaws.IPut.throw-op-ok X Y V s
excModel _ (ax-end-put X Y V s)      = ExcLaws.IPut.end-op-ok X Y V s
excModel _ (ax-catch-fopen X Y V p)  = λ ρ t → ExcLaws.IFopen.catch-op-ok X Y V p ρ (lower t)
excModel _ (ax-throw-fopen X Y V p)  = ExcLaws.IFopen.throw-op-ok X Y V p
excModel _ (ax-end-fopen X Y V p)    = ExcLaws.IFopen.end-op-ok X Y V p
excModel _ (ax-catch-fread X Y V)    = λ ρ t → ExcLaws.IFread.catch-op-ok X Y V ρ (lower t)
excModel _ (ax-throw-fread X Y V)    = ExcLaws.IFread.throw-op-ok X Y V
excModel _ (ax-end-fread X Y V)      = ExcLaws.IFread.end-op-ok X Y V
excModel _ (ax-catch-fwrite X Y V s) = λ ρ t → ExcLaws.IFwrite.catch-op-ok X Y V s ρ (lower t)
excModel _ (ax-throw-fwrite X Y V s) = ExcLaws.IFwrite.throw-op-ok X Y V s
excModel _ (ax-end-fwrite X Y V s)   = ExcLaws.IFwrite.end-op-ok X Y V s
excModel _ (ax-catch-fclose X Y V)   = λ ρ t → ExcLaws.IFclose.catch-op-ok X Y V ρ (lower t)
excModel _ (ax-throw-fclose X Y V)   = ExcLaws.IFclose.throw-op-ok X Y V
excModel _ (ax-end-fclose X Y V)     = ExcLaws.IFclose.end-op-ok X Y V



-- module InterTheory (X : Set) (Y V : Set₁) where

--   private
--     module L = ExcLaws X Y V
--   data InterAx : ∀ {Γ V} → Equation Full Γ V → Set₂ where

module InterTheory where

  data InterAx : Theory Full where
    ax-catch-get    : ∀ X Y V     → InterAx (liftΓ (ExcLaws.IGet.catch-op X Y V))
    ax-throw-get    : ∀ X Y V     → InterAx (ExcLaws.IGet.throw-op X Y V)
    ax-end-get      : ∀ X Y V     → InterAx (ExcLaws.IGet.end-op X Y V)

    ax-catch-put    : ∀ X Y V s   → InterAx (liftΓ (ExcLaws.IPut.catch-op X Y V s))
    ax-throw-put    : ∀ X Y V s   → InterAx (ExcLaws.IPut.throw-op X Y V s)
    ax-end-put      : ∀ X Y V s   → InterAx (ExcLaws.IPut.end-op X Y V s)

    ax-catch-fopen  : ∀ X Y V p   → InterAx (liftΓ (ExcLaws.IFopen.catch-op X Y V p))
    ax-throw-fopen  : ∀ X Y V p   → InterAx (ExcLaws.IFopen.throw-op X Y V p)
    ax-end-fopen    : ∀ X Y V p   → InterAx (ExcLaws.IFopen.end-op X Y V p)

    ax-catch-fread  : ∀ X Y V     → InterAx (liftΓ (ExcLaws.IFread.catch-op X Y V))
    ax-throw-fread  : ∀ X Y V     → InterAx (ExcLaws.IFread.throw-op X Y V)
    ax-end-fread    : ∀ X Y V     → InterAx (ExcLaws.IFread.end-op X Y V)

    ax-catch-fwrite : ∀ X Y V s   → InterAx (liftΓ (ExcLaws.IFwrite.catch-op X Y V s))
    ax-throw-fwrite : ∀ X Y V s   → InterAx (ExcLaws.IFwrite.throw-op X Y V s)
    ax-end-fwrite   : ∀ X Y V s   → InterAx (ExcLaws.IFwrite.end-op X Y V s)

    ax-catch-fclose : ∀ X Y V     → InterAx (liftΓ (ExcLaws.IFclose.catch-op X Y V))
    ax-throw-fclose : ∀ X Y V     → InterAx (ExcLaws.IFclose.throw-op X Y V)
    ax-end-fclose   : ∀ X Y V     → InterAx (ExcLaws.IFclose.end-op X Y V)

  interModel : Models InterAx {C = Continuation} algD
  interModel _ (ax-catch-get X Y V)      = λ ρ t → ExcLaws.IGet.catch-op-ok X Y V ρ (lower t)
  interModel _ (ax-throw-get X Y V)      = ExcLaws.IGet.throw-op-ok X Y V
  interModel _ (ax-end-get X Y V)        = ExcLaws.IGet.end-op-ok X Y V

  interModel _ (ax-catch-put X Y V s)    = λ ρ t → ExcLaws.IPut.catch-op-ok X Y V s ρ (lower t)
  interModel _ (ax-throw-put X Y V s)    = ExcLaws.IPut.throw-op-ok X Y V s
  interModel _ (ax-end-put X Y V s)      = ExcLaws.IPut.end-op-ok X Y V s

  interModel _ (ax-catch-fopen X Y V p)  = λ ρ t → ExcLaws.IFopen.catch-op-ok X Y V p ρ (lower t)
  interModel _ (ax-throw-fopen X Y V p)  = ExcLaws.IFopen.throw-op-ok X Y V p
  interModel _ (ax-end-fopen X Y V p)    = ExcLaws.IFopen.end-op-ok X Y V p

  interModel _ (ax-catch-fread X Y V)    = λ ρ t → ExcLaws.IFread.catch-op-ok X Y V ρ (lower t)
  interModel _ (ax-throw-fread X Y V)    = ExcLaws.IFread.throw-op-ok X Y V
  interModel _ (ax-end-fread X Y V)      = ExcLaws.IFread.end-op-ok X Y V

  interModel _ (ax-catch-fwrite X Y V s) = λ ρ t → ExcLaws.IFwrite.catch-op-ok X Y V s ρ (lower t)
  interModel _ (ax-throw-fwrite X Y V s) = ExcLaws.IFwrite.throw-op-ok X Y V s
  interModel _ (ax-end-fwrite X Y V s)   = ExcLaws.IFwrite.end-op-ok X Y V s

  interModel _ (ax-catch-fclose X Y V)   = λ ρ t → ExcLaws.IFclose.catch-op-ok X Y V ρ (lower t)
  interModel _ (ax-throw-fclose X Y V)   = ExcLaws.IFclose.throw-op-ok X Y V
  interModel _ (ax-end-fclose X Y V)     = ExcLaws.IFclose.end-op-ok X Y V