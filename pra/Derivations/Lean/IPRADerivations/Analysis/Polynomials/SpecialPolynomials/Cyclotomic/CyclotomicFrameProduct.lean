import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPacking

/-! # Polynomial matrices for the product of two frames

Form the ordinary product on the full power basis and store its
constant columns. Both factors commute with each power shift, so
expanding these columns recovers the whole product. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (subst_args)
open LeanProofs.IPRA.QBody (mulArgs intertwines_mul qt_trans qt_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def productArgs (T P U V p x : PTm n) :=
  let z := pairT p (frameArgs P U V x)
  mulArgs (-ZT.ofNat T) (ZT.ofNat one) (U*phi P) z z

ipra_subst productArgs [mulArgs,subst_args,ZT.subst_neg,ZT.subst_ofNat,phi,frameArgs,subst_pairT]

private def readProduct (t order size other : PTm 2) : PTm 2 :=
  let read (f : PTm 2) := inst2 f zero (var 1)
  productArgs (read t) (read order) (read size) (read other) (var 0) (var 1)

def frameProduct (R M : QBody) (t order size other : PTm 2) :=
  pack ((target R).mul (target M)) order size (readProduct t order size other)

private theorem read_product (t order size other : PTm 2) (T P U V p x : PTm n)
    (ht : Γ ⊢[PRAAx] inst2 t zero x ≐ T) (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hv : Γ ⊢[PRAAx] inst2 other zero x ≐ V) :
    Γ ⊢[PRAAx] inst2 (readProduct t order size other) p x ≐ productArgs T P U V p x := by
  change Γ ⊢[PRAAx] Syn.subst ![p,x] (readProduct t order size other) ≐ _
  simp only [readProduct,subst_productArgs,subst_inst2,Syn.subst_var,PTm.subst_zero]
  change Γ ⊢[PRAAx] productArgs (inst2 t zero x) (inst2 order zero x) (inst2 size zero x)
    (inst2 other zero x) p x ≐ _
  ipra_rw [ht,ho,hu,hv] using [subst_productArgs,subst_inst2]

theorem source_product_frame (R M : QBody) (t order size other : PTm 2) (T P U V p x s j : PTm n)
    (ht : Γ ⊢[PRAAx] inst2 t zero x ≐ T) (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hv : Γ ⊢[PRAAx] inst2 other zero x ≐ V)
    (hs : Γ ⊢[PRAAx] lt s (U*phi P)) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] QT.eqFm ((source (frameProduct R M t order size other)).cell s j
      (pairT p (frameArgs P V U x)))
      (((target R).mul (target M)).cell s (j*phi P+zero) (productArgs T P U V p x)) :=
  source_pack _ order size _ P U V p x _ s j ho hu
    (read_product t order size other T P U V p x ht ho hu hv) hs hj

theorem target_product_frame (R M : QBody) (t order size other : PTm 2) (T P U V p x s r : PTm n)
    (ht : Γ ⊢[PRAAx] inst2 t zero x ≐ T) (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hv : Γ ⊢[PRAAx] inst2 other zero x ≐ V)
    (hp : Γ ⊢[PRAAx] le one P) (hs : Γ ⊢[PRAAx] lt s (U*phi P))
    (hr : Γ ⊢[PRAAx] lt r (U*phi P)) :
    Γ ⊢[PRAAx] QT.eqFm ((target (frameProduct R M t order size other)).cell s r
      (pairT p (frameArgs P U V x)))
      (((target R).mul (target M)).cell s r (productArgs T P U V p x)) := by
  have q := ZB.rowMajor_index U (phi P) r hr
  have h := q.andE₂.andE₂
  let a := -ZT.ofNat T
  let b : ZT n := ZT.ofNat one
  refine qt_trans ((target _).cell_congr _ (.eqRefl s) h)
    (qt_trans ?_ (qt_symm (((target R).mul (target M)).cell_congr _ (.eqRefl s) h)))
  refine target_pack _ _ _ _ a b P U V p x _ s _ _ ho hu
    (read_product t order size other T P U V p x ht ho hu hv) hp hs q.andE₁ q.andE₂.andE₁ ?_
  exact intertwines_mul _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (target_respects R a b P U V _ x p hp q.andE₂.andE₁)
    (target_respects M a b P U V _ x p hp q.andE₂.andE₁)

#print axioms source_product_frame
#print axioms target_product_frame

end LeanProofs.IPRA.Analysis.CyclotomicFrame
