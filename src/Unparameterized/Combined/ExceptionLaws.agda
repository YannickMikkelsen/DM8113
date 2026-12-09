module Unparameterized.Combined.ExceptionLaws (S : Set) (A : Set₁) where

open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
open import Data.Product using (_×_; _,_; Σ)
open import Data.Unit   using (⊤)
open import Level using (suc; zero; Lift; lift; lower)

open import Unparameterized.Core.Free
open import Unparameterized.Core.Lawful
open import Unparameterized.Effects.Exception
open import Unparameterized.Effects.State
open import Unparameterized.Effects.File
open import Unparameterized.Core.EquationalTheory
open import Unparameterized.Combined.Algebra S A

open Functor ⦃...⦄

-- Exception laws (core equations and bind laws) against the combined algebra

module ExcLaws (Σ : Set₁ → Set₁) ⦃ fΣ : Functor Σ ⦄
               (L : Lawful Σ)
               (D : Set₁)
               (αD : Σ D → D) where

  open Gen Σ L D αD
  open Lawful L

  ----------------------------------------------------------------------
  -- Kerne-ligninger for catch, end og throw

  data CVar (X : Set) : Set₁ where
    hv : CVar X
    kv : X → CVar X

  catch-end : (X : Set) → Equation ExcSig (Lift (suc zero) X) (CVar X)
  catch-end X =
      (λ { (lift x) → op (i₁ (catch (λ j → op (i₁ (end j x))) (pure hv) λ a → pure (kv a))) })
    ≐ (λ { (lift x) → pure (kv x) })

  catch-end-ok : ∀ X → respects {C = C} algE (catch-end X)
  catch-end-ok X ρ (lift t) = refl

  catch-throw : (X : Set) → Equation ExcSig (Lift (suc zero) ⊤) (CVar X)
  catch-throw X =
      (λ { (lift _) → op (i₁ (catch (λ j → op (i₁ throw)) (pure hv) λ a → pure (kv a))) })
    ≐ (λ { (lift _) → pure hv })

  catch-throw-ok : ∀ X → respects {C = C} algE (catch-throw X)
  catch-throw-ok X ρ (lift _) = refl

  -- catch (λ _ → end i x) h k ≡ end i x    i ≠ j, dvs. j forekommer ikke i kroppen
  end-through : (X W : Set) → Equation ExcSig (J W × W) (CVar X)
  end-through X W = (λ (i , x) → op (i₁ (catch (λ _ → op (i₁ (end i x))) (pure hv) λ a → pure (kv a))))
                    ≐ (λ (i , x) → op (i₁ (end i x)))

  end-through-ok : ∀ X W → respects {C = C} algE (end-through X W)
  end-through-ok X W ρ t = refl

  ----------------------------------------------------------------------
  -- Hjælpelemmaer

  fold-op₂ : ∀ {R Z : Set₁} (g : Z → C) (f : R → Free ExcSig Z) (x : Σ (Free ExcSig R)) (hd : D)
           → fold g algE (op (i₂ x) >>= f) hd
           ≡ αD (fmap (λ a → fold g algE (a >>= f) hd) x)
  fold-op₂ g f x hd = cong αD
    (trans (fmap-∘ (λ (m : C) → m hd) (fold g algE) (fmap (λ a → a >>= f) x))
           (fmap-∘ (λ b → fold g algE b hd) (λ a → a >>= f) x))

  module Op (B : Set) (o : ∀ {K : Set₁} → (B → K) → Σ K) (nat : Natural Σ B o) where

    fold-o : ∀ {Z : Set₁} (g : Z → C) (c : B → Free ExcSig Z) (hd : D)
           → fold g algE (op (i₂ (o c))) hd ≡ αD (o (λ b → fold g algE (c b) hd))
    fold-o g cont hd =
      cong αD (trans (cong (fmap (λ (m : C) → m hd)) (nat (fold g algE) cont))
                     (nat (λ (m : C) → m hd) (λ b → fold g algE (cont b))))

  ----------------------------------------------------------------------
  -- Bind-ligninger: end-bind, throw-bind, catch-distr og catch-bind

  module Bind (X : Set) (Y V : Set₁) where

    end-bind : Equation ExcSig (J X × X × (Y → Free ExcSig V)) V
    end-bind = (λ{ (j , x , f) → (op (i₁ (end j x))) >>= f })
               ≐ (λ{ (j , x , f) → op (i₁ (end j x)) })

    end-bind-ok : respects {C = C} algE end-bind
    end-bind-ok ρ (j , x , f) = refl

    throw-bind : Equation ExcSig (Y → Free ExcSig V) V
    throw-bind = (λ f → (op (i₁ throw)) >>= f) ≐ λ f → op (i₁ throw)

    throw-bind-ok : respects {C = C} algE throw-bind
    throw-bind-ok ρ f = refl

    catch-distr : Equation ExcSig ((J X → Free ExcSig Y) × Free ExcSig Y × (X → Free ExcSig Y) × (Y → Free ExcSig V)) V
    catch-distr = (λ{ (p , h , k , f) → op (i₁ (catch p h k)) >>= f })
                  ≐ λ{ (p , h , k , f) → op (i₁ (catch (λ j → (p j) >>= f) (h >>= f) λ a → (k a) >>= f)) }

    catch-distr-ok : respects {C = C} algE catch-distr
    catch-distr-ok ρ (p , h , k , f) = refl

    {-# NO_POSITIVITY_CHECK #-}
    data NoPure {R : Set₁} : Free ExcSig R → Set₁ where
      np-throw : NoPure (op (i₁ throw))
      np-end   : ∀ {W} (j : J W) (y : W) → NoPure (op (i₁ (end j y)))
      np-op    : (x : Σ (Free ExcSig R)) → All NoPure x → NoPure (op (i₂ x))
      np-catch : ∀ {W} (p : J W → Free ExcSig R) (h : Free ExcSig R) (k : W → Free ExcSig R)
               → (∀ j → NoPure (p j)) → NoPure h → (∀ a → NoPure (k a))
               → NoPure (op (i₁ (catch p h k)))

    {-# NO_POSITIVITY_CHECK #-}
    data WF {R : Set₁} : Free ExcSig R → Set₁ where
      wf-pure  : ∀ y → WF (pure y)
      wf-throw : WF (op (i₁ throw))
      wf-end   : ∀ {W} (j : J W) (y : W) → WF (op (i₁ (end j y)))
      wf-op    : (x : Σ (Free ExcSig R)) → All WF x → WF (op (i₂ x))
      wf-catch : ∀ {W} (p : J W → Free ExcSig R) (h : Free ExcSig R) (k : W → Free ExcSig R)
               → (∀ j → NoPure (p j)) → WF h → (∀ a → WF (k a))
               → WF (op (i₁ (catch p h k)))

    {-# TERMINATING #-}
    np-bind : ∀ {R Z : Set₁} (g : Z → C) (f₁ f₂ : R → Free ExcSig Z) {q : Free ExcSig R}
            → NoPure q → fold g algE (q >>= f₁) ≡ fold g algE (q >>= f₂)
    np-bind g f₁ f₂ np-throw = refl
    np-bind g f₁ f₂ (np-end j y) = refl
    np-bind g f₁ f₂ (np-op x nx) =
      funext (λ hd →
        trans (fold-op₂ g f₁ x hd)
        (trans (cong αD (all-cong NoPure
                          (λ a → fold g algE (a >>= f₁) hd)
                          (λ a → fold g algE (a >>= f₂) hd)
                          x nx
                          (λ a na → cong (λ (F : C) → F hd) (np-bind g f₁ f₂ na))))
               (sym (fold-op₂ g f₂ x hd))))
    np-bind g f₁ f₂ (np-catch b h k nb nh nk) =
      cong₃ (λ B Hh K → λ hd → B (λ x → K x hd) (Hh hd))
            (funext (λ j → np-bind g f₁ f₂ (nb j)))
            (np-bind g f₁ f₂ nh)
            (funext (λ a → np-bind g f₁ f₂ (nk a)))

    {-# TERMINATING #-}
    main : ∀ (ρ : Y → C) (k : X → Free ExcSig Y) {p : Free ExcSig (Lift (suc zero) X)} → WF p → ∀ hd
         → fold ρ algE (p >>= λ { (lift x) → op (i₁ (end (λ a → fold ρ algE (k a) hd) x)) }) hd
           ≡ fold ρ algE (p >>= λ { (lift x) → k x }) hd
    main ρ k (wf-pure (lift y)) hd = refl
    main ρ k wf-throw          hd = refl
    main ρ k (wf-end j y)      hd = refl
    main ρ k (wf-op x wx)      hd =
      trans (fold-op₂ ρ f₁ x hd)
      (trans (cong αD (all-cong WF
                        (λ a → fold ρ algE (a >>= f₁) hd)
                        (λ a → fold ρ algE (a >>= f₂) hd)
                        x wx
                        (λ a wa → main ρ k wa hd)))
             (sym (fold-op₂ ρ f₂ x hd)))
      where
        f₁ : Lift (suc zero) X → Free ExcSig Y
        f₁ (lift x') = op (i₁ (end (λ a → fold ρ algE (k a) hd) x'))
        f₂ : Lift (suc zero) X → Free ExcSig Y
        f₂ (lift x') = k x'
    main ρ k (wf-catch b h' k'' nb wh wk) hd =
      cong₃ (λ B Jv Hv → B Jv Hv)
            (funext (λ j → np-bind ρ
                (λ { (lift x) → op (i₁ (end (λ a → fold ρ algE (k a) hd) x)) })
                (λ { (lift x) → k x })
                (nb j)))
            (funext (λ a → main ρ k (wk a) hd))
            (main ρ k wh hd)

    record WFTerm : Set₁ where
      constructor wft
      field
        term : Free ExcSig (Lift (suc zero) X)
        wf   : WF term

    -- catch (λ j → p >>= end j) throw k ≡ p >>= k    (p veldannet)
    catch-bind : Equation ExcSig (WFTerm × (X → Free ExcSig Y)) Y
    catch-bind = (λ{ (wft p _ , k) → op (i₁ (catch {A = X}
                                                (λ j → p >>= λ {(lift x) → op (i₁ (end j x)) })
                                                (op (i₁ throw))
                                                k)) })
                 ≐ (λ{ (wft p _ , k) → p >>= λ { (lift x) → k x} })

    catch-bind-ok : respects {C = C} algE catch-bind
    catch-bind-ok ρ (wft p wf , k) = funext (λ hd → main ρ k wf hd)

  ----------------------------------------------------------------------
  -- Interaktionslove: catch-op, throw-op og end-op for en vilkårlig operation o

  module Inter (B : Set)
               (o : ∀ {K : Set₁} → (B → K) → Σ K)
               (nat : Natural Σ B o)
               (X : Set) (Y V : Set₁) where

    open Op B o nat

    data MVar : Set₁ where
      hv : MVar
      kv : X → MVar
      mv : J X → B → MVar

    -- catch (λ j → o (λ b → m j b)) h k ≡ o (λ b → catch (λ j → m j b) h k)
    catch-op : Equation ExcSig (Lift (suc zero) ⊤) MVar
    catch-op =
        (λ { (lift _) → op (i₁ (catch {A = X}
                                     (λ j → op (i₂ (o (λ b → pure (mv j b)))))
                                     (pure hv)
                                     (λ a → pure (kv a)))) })
      ≐ (λ { (lift _) → op (i₂ (o (λ b → op (i₁ (catch {A = X}
                                                       (λ j → pure (mv j b))
                                                       (pure hv)
                                                       (λ a → pure (kv a))))))) })

    catch-op-ok : respects {C = C} algE catch-op
    catch-op-ok ρ (lift _) = funext (λ hd →
      trans (fold-o ρ (λ b → pure (mv (λ x → ρ (kv x) hd) b)) (ρ hv hd))
            (sym (fold-o ρ (λ b → op (i₁ (catch {A = X}
                                            (λ j → pure (mv j b))
                                            (pure hv)
                                            (λ a → pure (kv a))))) hd)))

    -- throw >>= (λ _ → o f) ≡ throw
    throw-op : Equation ExcSig (B → Free ExcSig V) V
    throw-op = (λ f → (op (i₁ throw)) >>= λ (_ : Y) → op (i₂ (o f))) ≐ λ f → op (i₁ throw)

    throw-op-ok : respects {C = C} algE throw-op
    throw-op-ok ρ f = refl

    -- end j x >>= (λ _ → o f) ≡ end j x
    end-op : Equation ExcSig (J X × X × (B → Free ExcSig V)) V
    end-op = (λ{ (j , x , f) → (op (i₁ (end j x))) >>= λ (_ : Y) → op (i₂ (o f)) })
             ≐ (λ{ (j , x , f) → op (i₁ (end j x)) })

    end-op-ok : respects {C = C} algE end-op
    end-op-ok ρ (j , x , f) = refl

  ----------------------------------------------------------------------
  -- Tensor: to operationer o₁, o₂ kommuterer, hvis algebraen gør (commD)

  module Comm (B₁ B₂ : Set)
              (o₁ : ∀ {K : Set₁} → (B₁ → K) → Σ K) (n₁ : Natural Σ B₁ o₁)
              (o₂ : ∀ {K : Set₁} → (B₂ → K) → Σ K) (n₂ : Natural Σ B₂ o₂)
              (commD : ∀ (u : B₁ → B₂ → D)
                     → αD (o₁ (λ a₁ → αD (o₂ (λ a₂ → u a₁ a₂))))
                     ≡ αD (o₂ (λ a₂ → αD (o₁ (λ a₁ → u a₁ a₂))))) where

    open Op B₁ o₁ n₁ renaming (fold-o to fold-o₁)
    open Op B₂ o₂ n₂ renaming (fold-o to fold-o₂)

    data KVar : Set₁ where
      kk : B₁ → B₂ → KVar

    -- o₁ (λ a₁ → o₂ (λ a₂ → k a₁ a₂)) ≡ o₂ (λ a₂ → o₁ (λ a₁ → k a₁ a₂))
    comm : Equation ExcSig (Lift (suc zero) ⊤) KVar
    comm =
        (λ { (lift _) → op (i₂ (o₁ (λ a₁ → op (i₂ (o₂ (λ a₂ → pure (kk a₁ a₂))))))) })
      ≐ (λ { (lift _) → op (i₂ (o₂ (λ a₂ → op (i₂ (o₁ (λ a₁ → pure (kk a₁ a₂))))))) })

    comm-ok : respects {C = C} algE comm
    comm-ok ρ (lift _) = funext (λ hd →
      trans (fold-o₁ ρ (λ a₁ → op (i₂ (o₂ (λ a₂ → pure (kk a₁ a₂))))) hd)
      (trans (cong (λ u → αD (o₁ u))
                   (funext (λ a₁ → fold-o₂ ρ (λ a₂ → pure (kk a₁ a₂)) hd)))
      (trans (commD (λ a₁ a₂ → ρ (kk a₁ a₂) hd))
      (trans (cong (λ u → αD (o₂ u))
                   (funext (λ a₂ → sym (fold-o₁ ρ (λ a₁ → pure (kk a₁ a₂)) hd))))
             (sym (fold-o₂ ρ (λ a₂ → op (i₂ (o₁ (λ a₁ → pure (kk a₁ a₂))))) hd))))))

  data ExcAx : ∀ {Γ A : Set₁} → Equation ExcSig Γ A → Set₂ where
    ax-catch-end   : ∀ X       → ExcAx (catch-end X)
    ax-catch-throw : ∀ X       → ExcAx (catch-throw X)
    ax-end-through : ∀ X W     → ExcAx (end-through X W)
    ax-catch-bind  : ∀ X Y V   → ExcAx (Bind.catch-bind X Y V)
    ax-end-bind    : ∀ X Y V   → ExcAx (Bind.end-bind X Y V)
    ax-throw-bind  : ∀ X Y V   → ExcAx (Bind.throw-bind X Y V)
    ax-catch-distr : ∀ X Y V   → ExcAx (Bind.catch-distr X Y V)

  excModel : Models ExcAx {C = C} algE
  excModel _ (ax-catch-end X)     = catch-end-ok X
  excModel _ (ax-catch-throw X)   = catch-throw-ok X
  excModel _ (ax-end-through X W) = end-through-ok X W
  excModel _ (ax-catch-bind X Y V)  = Bind.catch-bind-ok X Y V
  excModel _ (ax-end-bind X Y V)    = Bind.end-bind-ok X Y V
  excModel _ (ax-throw-bind X Y V)  = Bind.throw-bind-ok X Y V
  excModel _ (ax-catch-distr X Y V) = Bind.catch-distr-ok X Y V