module Unparameterized.Effects.File where

open import Data.String  using (String)
open import Data.Product using (_×_; _,_)
open import Data.Unit    using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Unparameterized.Core.Free
open import Unparameterized.Core.Lawful
open Functor ⦃...⦄

-- Én konstruktør pr. operation, ingen Opr
data FileOpS (K : Set₁) : Set₁ where
  fopen  : String → K → FileOpS K
  fread  : (String → K) → FileOpS K
  fwrite : String → K → FileOpS K
  fclose : K → FileOpS K

instance
  fFile : Functor FileOpS
  fFile = record { fmap = λ where
    f (fopen p k)  → fopen p (f k)
    f (fread k)    → fread (λ s → f (k s))
    f (fwrite s k) → fwrite s (f k)
    f (fclose k)   → fclose (f k) }

-- Semantik: tilstanden er kun filens indhold (som før)
HFile : Set₁ → Set₁
HFile R = String → R × String

algFile : ∀ {R : Set₁} → FileOpS (HFile R) → HFile R
algFile (fopen _ k)  m = k m
algFile (fread k)    m = k m m
algFile (fwrite s k) m = k s        -- overskriver
algFile (fclose k)   m = k m

PosFile : ∀ {X : Set₁} → FileOpS X → Set
PosFile (fopen _ _)  = ⊤
PosFile (fread _)    = String
PosFile (fwrite _ _) = ⊤
PosFile (fclose _)   = ⊤

childFile : ∀ {X : Set₁} (x : FileOpS X) → PosFile x → X
childFile (fopen _ k)  _ = k
childFile (fread k)    s = k s
childFile (fwrite _ k) _ = k
childFile (fclose k)   _ = k

fmap-∘File : ∀ {X Y Z : Set₁} (g : Y → Z) (f : X → Y) (x : FileOpS X)
           → fmap g (fmap f x) ≡ fmap (λ a → g (f a)) x
fmap-∘File g f (fopen _ k)  = refl
fmap-∘File g f (fread k)    = refl
fmap-∘File g f (fwrite _ k) = refl
fmap-∘File g f (fclose k)   = refl

fmap-idFile : ∀ {X : Set₁} (x : FileOpS X) → fmap (λ a → a) x ≡ x
fmap-idFile (fopen _ k)  = refl
fmap-idFile (fread k)    = refl
fmap-idFile (fwrite _ k) = refl
fmap-idFile (fclose k)   = refl

fmap-congFile : ∀ {X Y : Set₁} (f g : X → Y) (x : FileOpS X)
              → (∀ i → f (childFile x i) ≡ g (childFile x i))
              → fmap f x ≡ fmap g x
fmap-congFile f g (fopen p k)  h = cong (fopen p) (h tt)
fmap-congFile f g (fread k)    h = cong fread (funext h)
fmap-congFile f g (fwrite s k) h = cong (fwrite s) (h tt)
fmap-congFile f g (fclose k)   h = cong fclose (h tt)

lawfulFile : Lawful FileOpS
lawfulFile = record
  { Pos = PosFile 
  ; child = childFile 
  ; fmap-∘ = fmap-∘File
  ; fmap-id = fmap-idFile 
  ; fmap-cong-child = fmap-congFile }