module Unparameterized.Core.Lawful where

open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Unparameterized.Core.Free
open Functor ⦃...⦄

-- Det Gen skal vide om en signatur-funktor Σ udover at den er en Functor:
--  Pos x           : indeksmængden for børnene i x
--  child x i       : barnet på plads i
--  fmap-∘          : fmap bevarer komposition
--  fmap-cong-child : fmap f x ≡ fmap g x, hvis f og g er ens på alle børn
record Lawful (Σ : Set₁ → Set₁) ⦃ fΣ : Functor Σ ⦄ : Set₂ where
  field
    Pos    : ∀ {X : Set₁} → Σ X → Set
    child  : ∀ {X : Set₁} (x : Σ X) → Pos x → X
    fmap-∘ : ∀ {X Y Z : Set₁} (g : Y → Z) (f : X → Y) (x : Σ X)
           → fmap g (fmap f x) ≡ fmap (λ a → g (f a)) x
    fmap-id : ∀ {X : Set₁} (x : Σ X) → fmap (λ a → a) x ≡ x
    fmap-cong-child : ∀ {X Y : Set₁} (f g : X → Y) (x : Σ X)
                    → (∀ i → f (child x i) ≡ g (child x i))
                    → fmap f x ≡ fmap g x

-- Summen af to lovlige funktorer er lovlig
lawful+ : ∀ {F G : Set₁ → Set₁} ⦃ fF : Functor F ⦄ ⦃ fG : Functor G ⦄
        → Lawful F → Lawful G → Lawful (F + G)
lawful+ {F} {G} ⦃ fF ⦄ ⦃ fG ⦄ lF lG = record
  { Pos             = Pos+
  ; child           = child+
  ; fmap-∘          = fmap-∘+
  ; fmap-id         = fmap-id+
  ; fmap-cong-child = fmap-cong+
  }
  where
    module LF = Lawful lF
    module LG = Lawful lG

    Pos+ : ∀ {X : Set₁} → (F + G) X → Set
    Pos+ (i₁ x) = LF.Pos x
    Pos+ (i₂ y) = LG.Pos y

    child+ : ∀ {X : Set₁} (x : (F + G) X) → Pos+ x → X
    child+ (i₁ x) i = LF.child x i
    child+ (i₂ y) i = LG.child y i

    fmap-∘+ : ∀ {X Y Z : Set₁} (g : Y → Z) (f : X → Y) (x : (F + G) X)
            → fmap g (fmap f x) ≡ fmap (λ a → g (f a)) x
    fmap-∘+ g f (i₁ x) = cong i₁ (LF.fmap-∘ g f x)
    fmap-∘+ g f (i₂ y) = cong i₂ (LG.fmap-∘ g f y)

    fmap-id+ : ∀ {X : Set₁} (x : (F + G) X) → fmap (λ a → a) x ≡ x
    fmap-id+ (i₁ x) = cong i₁ (LF.fmap-id x)
    fmap-id+ (i₂ y) = cong i₂ (LG.fmap-id y)

    fmap-cong+ : ∀ {X Y : Set₁} (f g : X → Y) (x : (F + G) X)
               → (∀ i → f (child+ x i) ≡ g (child+ x i))
               → fmap f x ≡ fmap g x
    fmap-cong+ f g (i₁ x) h = cong i₁ (LF.fmap-cong-child f g x h)
    fmap-cong+ f g (i₂ y) h = cong i₂ (LG.fmap-cong-child f g y h)