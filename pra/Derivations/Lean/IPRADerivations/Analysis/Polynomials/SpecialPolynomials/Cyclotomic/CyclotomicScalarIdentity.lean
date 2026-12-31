import IPRADerivations.Algebra.QuadraticPullback
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicAdjoint
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFullFrame
import IPRADerivations.Foundations.BlockCoordinates

/-! # Scalar identity matrices over a cyclotomic quotient

Store a single constant coefficient on the diagonal. Conjugation fixes
this integer, and reversing the constant power gives the constant vector
again. Reading a column therefore selects just one basis coordinate,
both before and after taking the adjoint. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ scale)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.BlockCoordinates (address)
open LeanProofs.IPRA.QBody
  (qt_trans selector product_column_selector conjugateTranspose conjugate_transpose_at conjArgs)
open CyclotomicPowerMatrix (inversePowers inverse_powers_at inverse_power subst_coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def scalarBody (size weight : PTm 2) : QT 4 :=
  let U := inst2 size zero (var 3)
  let c := inst2 weight zero (var 3)
  selector (ZT.ofNat c * ZT.ofNat (eqb (quo (var 1) U) (rem (var 1) U))) zero (var 0)

def scalarIdentity (size weight : PTm 2) := QBody.bundle (scalarBody size weight)

theorem scalar_identity_at (size weight : PTm 2) (U c x p i j h : PTm n)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hc : Γ ⊢[PRAAx] inst2 weight zero x ≐ c)
    (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] QT.eqFm ((scalarIdentity size weight).cell (i*U+j) h (pairT p x))
      (selector (ZT.ofNat c * ZT.ofNat (eqb i j)) zero h) := by
  have t := QBody.bundle_at (Γ := Γ) (scalarBody size weight) h ![i*U+j,p,x]
  simp only [scalarBody,selector,ZT.subst_mul,ZT.subst_ofNat,subst_eqb,subst_inst2,
    rem,quo,subst_ap2,PTm.subst_zero,Syn.subst_var] at t
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
  have d := div_mod_unique_at pos (congrAdd (mul_comm i U) (.eqRefl j)) hj
  have r := Common.congrEqb ((congrAp2 quoF (.eqRefl (i*U+j)) hu).eqTrans d.andE₁)
    ((congrAp2 remF (.eqRefl (i*U+j)) hu).eqTrans d.andE₂)
  refine qt_trans t (.andI ?_ (ZT.eq_refl _))
  let u := inst2 size zero x
  change Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (inst2 weight zero x) *
    ZT.ofNat (eqb (quo (i*U+j) u) (rem (i*U+j) u)) * ZT.ofNat (eqb h zero)) _
  apply ZT.derive
  simp only [selector,u,quo,rem,ZT.toZ_mul,ZT.toZ_ofNat,natEq hc,natEq r]

private theorem conjugate_scalar (c i j h : PTm n) {v : QT n}
    (g : Γ ⊢[PRAAx] QT.eqFm v (selector (ZT.ofNat c * ZT.ofNat (eqb j i)) zero h)) :
    Γ ⊢[PRAAx] QT.eqFm (QT.conj (ZT.ofNat one) v)
      (selector (ZT.ofNat c * ZT.ofNat (eqb i j)) zero h) := by
  refine .andI ?_ ?_
  · apply ZT.derive
    simp only [QT.conj,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq g.andE₁,ZT.toZ_eq g.andE₂]
    simp [selector,ZT.toZ_mul,ZT.toZ_ofNat,natEq (eqb_comm (Γ := Γ) j i)]
  · ipra_zlc [selector,QT.conj] -g.andE₂

theorem scalar_adjoint_at (order size weight : PTm 2) (P U c x p i j h : PTm n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hc : Γ ⊢[PRAAx] inst2 weight zero x ≐ c) (hp : Γ ⊢[PRAAx] le one P)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U) (hh : Γ ⊢[PRAAx] lt h (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm ((adjoint (scalarIdentity size weight) order size).cell (i*U+j) h (pairT p x))
      (selector (ZT.ofNat c * ZT.ofNat (eqb i j)) zero h) := by
  let X := scalarIdentity size weight
  let e := ZT.ofNat c * ZT.ofNat (eqb i j)
  have hz : Γ ⊢[PRAAx] lt zero (phi P) := le_trans (Common.one_le_succ h) hh
  refine qt_trans (adjoint_at X order size P U x p i j h ho hu hj)
    (qt_trans (product_column_selector inversePowers (conjugateTranspose X) (ZT.ofNat zero)
      (ZT.ofNat one) e (phi P) h (j*U+i) zero P (conjArgs (ZT.ofNat one) (pairT p x)) hz ?_) ?_)
  · ipra_enter [_hk] with [hi,hu,hc] using [QBody.subst_conjArgs,e,liftZ,subst_pairT,subst_inst2,
      ZT.subst_mul,ZT.subst_ofNat,subst_eqb]
    ipra_scope k sh Δ
    exact qt_trans (conjugate_transpose_at X (ZT.ofNat one) (sh j*sh U+sh i) k (pairT (sh p) (sh x)))
      (conjugate_scalar (sh c) (sh i) (sh j) k
        (scalar_identity_at size weight _ _ _ (sh p) (sh j) _ k hu hc hi))
  have z := inverse_power P h zero hp hh hz
  ipra_rw [add_zero (monus P zero)] at z using [ZT.subst_eq,subst_coefficient]
  have q := inverse_powers_at (Γ := Γ) P h zero
  have u : Γ ⊢[PRAAx] ZT.eq (inversePowers.cell h zero P).re (ZT.ofNat (eqb h zero)) :=
    ZT.eq_trans q.andE₁ z
  refine .andI ?_ ?_
  · ipra_zlc [scale,selector,e] ZT.toZ Γ e * u
  · ipra_zlc [scale,selector,e] ZT.toZ Γ e * q.andE₂

private theorem scalar_source (X : QBody) (P U V c x p s j : PTm n)
    (hs : Γ ⊢[PRAAx] lt s (U*phi P))
    (g : Γ ⊢[PRAAx] QT.eqFm (X.cell (quo s (phi P)*U+j) (rem s (phi P)) (pairT p x))
      (selector (ZT.ofNat c * ZT.ofNat (eqb (quo s (phi P)) j)) zero (rem s (phi P)))) :
    Γ ⊢[PRAAx] QT.eqFm ((source X).cell s j (pairT p (frameArgs P V U x)))
      (selector (ZT.ofNat c) (j*phi P+zero) s) := by
  have r := ZB.rowMajor_index U (phi P) s hs
  have hh := r.andE₂.andE₁
  have d := (Common.congrEqb r.andE₂.andE₂ (.eqRefl (j*phi P+zero))).eqTrans
    (address _ _ _ _ _ hh (le_trans (Common.one_le_succ _) hh))
  refine qt_trans ((source X).cell_congr _ r.andE₂.andE₂ (.eqRefl j))
    (qt_trans (source_at X P V U x p _ j _ hh) (qt_trans g (.andI ?_ (ZT.eq_refl _))))
  apply ZT.derive
  simp only [selector,ZT.toZ_mul,ZT.toZ_ofNat,natEq d,Q.mk_mul,map_mul]
  ring

theorem scalar_source_at (size weight : PTm 2) (P U V c x p s j : PTm n)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hc : Γ ⊢[PRAAx] inst2 weight zero x ≐ c)
    (hs : Γ ⊢[PRAAx] lt s (U*phi P)) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] QT.eqFm ((source (scalarIdentity size weight)).cell s j (pairT p (frameArgs P V U x)))
      (selector (ZT.ofNat c) (j*phi P+zero) s) :=
  scalar_source _ P U V c x p s j hs (scalar_identity_at size weight _ _ _ _ _ _ _ hu hc hj)

theorem scalar_adjoint_source (order size weight : PTm 2) (P U V c x p s j : PTm n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hc : Γ ⊢[PRAAx] inst2 weight zero x ≐ c) (hp : Γ ⊢[PRAAx] le one P)
    (hs : Γ ⊢[PRAAx] lt s (U*phi P)) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] QT.eqFm ((source (adjoint (scalarIdentity size weight) order size)).cell s j
      (pairT p (frameArgs P V U x))) (selector (ZT.ofNat c) (j*phi P+zero) s) := by
  have d := ZB.rowMajor_index U (phi P) s hs
  exact scalar_source _ P U V c x p s j hs
    (scalar_adjoint_at order size weight _ _ _ _ _ _ _ _ ho hu hc hp d.andE₁ hj d.andE₂.andE₁)

#print axioms scalar_identity_at
#print axioms scalar_adjoint_at
#print axioms scalar_source_at
#print axioms scalar_adjoint_source

end LeanProofs.IPRA.Analysis.CyclotomicFrame
