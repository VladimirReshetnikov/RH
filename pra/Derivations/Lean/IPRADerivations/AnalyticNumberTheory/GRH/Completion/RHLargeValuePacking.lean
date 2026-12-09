import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ValuePathSearch
import IPRADerivations.Core.Pairing
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# The large-value search for tables given by terms of the context

`ValuePathSearch.large_log_deriv_of_cap` runs a bounded search whose data (table, degree, radii,
threshold, start and step of the segment) are programs `PTm 1` of one datum `x`, because the search
index is a primitive recursion in the datum. A table that arises at a node of a scan is a term in
the variables of the context, not a program of one number. This module packs the variables.

For terms over `k + 1` variables:

* `datum k` is the right-nested pair of the variables `var 0, …, var k`, and `packed t` is the term
  `t` read as a program of that datum (each variable replaced by the corresponding projection);
* `packed_at`: `inst1 (packed t) (datum k) ≐ t` in every context (`Core.Pairing.pairVectorField_eq`);
* `foundIndex T d R S thr z0 h N` is the search index
  `LargeValueSearch.largeIndex` of the packed data at the datum `datum k`;
* `walkPoint R S z0 h i = (R/S)·(z0 + i·h)` is the `i`-th point of the walk in the coordinate of the
  table.

**`large_log_deriv_terms`.** The statement of `ValuePathSearch.large_log_deriv_of_cap` with terms
`T d R S thr z0 h` of the context in place of programs: under the same hypotheses (length of the
table, `R, S ≥ 1`, the disk cap on `|w| ≤ R/S`, the two endpoints in `|u| ≤ r/s ≤ p/(p+1)`, the step
bound, the margin at the start, the small value at the end, the gap and the two payments), the
index `i = foundIndex …` satisfies `i < N` and, at `w = walkPoint R S z0 h i`,

    |T(w)| ≥ (u c^N)/(v (c+2)^N),    |T'(w)/T(w)| ≥ (S·thr)/R,    |w| ≤ (R p)/(S (p+1)).

Not proved here: every hypothesis of `large_log_deriv_of_cap` remains a hypothesis; this module
only transports them along the equations `packed_at`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLargeValuePacking

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalHorner (evaluate qmul subst_qmul)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalTranslation (evaluate_congr)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open LargeValueChain (logDeriv)
open LargeValueSearch (largeIndex)
open ValuePathSegment (segPoint segment subst_segPoint)
open ValuePathSearch (capTable large_log_deriv_of_cap)

/-! ### Packing the variables of the context -/

section Packing

variable {k : ℕ} {Γ : List (Fm PTm (k+1))}

/-- The datum that packs the variables `var 0, …, var k`. -/
def datum (k : ℕ) : PTm (k+1) := pairVector k (fun i => var i)

/-- A term of `k + 1` variables as a program of the datum. -/
def packed (t : PTm (k+1)) : PTm 1 := Syn.subst (pairVectorField k (var 0)) t

/-- The packed program at the datum is the term. -/
theorem packed_at (t : PTm (k+1)) : Γ ⊢[PRAAx] inst1 (packed t) (datum k) ≐ t := by
  have h : Γ ⊢[PRAAx] Syn.subst (fun i => Syn.subst ![datum k] (pairVectorField k (var 0) i)) t ≐
      Syn.subst (fun i => (var i : PTm (k+1))) t :=
    Prf.eqCongr t fun i => by
      rw [subst_pairVectorField]
      simp only [Syn.subst_var, Matrix.cons_val_zero]
      exact pairVectorField_eq k (fun i => var i) (.eqRefl _) i
  have e : Syn.subst (fun i => (var i : PTm (k+1))) t = t := Syn.subst_id t
  rw [e] at h
  simpa only [inst1, packed, Syn.subst_subst] using h

end Packing

/-! ### Congruences -/

section Congruence

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The `i`-th point of the walk in the coordinate of the table: `(R/S)·(z0 + i·h)`. -/
abbrev walkPoint (R S z0 h i : PTm n) : PTm n := qmul (radiusPoint R S) (segPoint z0 h i)

theorem seg_congr {z z' h h' i i' : PTm n} (hz : Γ ⊢[PRAAx] z ≐ z') (hh : Γ ⊢[PRAAx] h ≐ h')
    (hi : Γ ⊢[PRAAx] i ≐ i') : Γ ⊢[PRAAx] segPoint z h i ≐ segPoint z' h' i' := by
  ipra_congr (segPoint (var 0) (var 1) (var 2) : PTm 3) with [hz, hh, hi]

theorem walk_congr {R R' S S' z z' h h' i i' : PTm n} (hR : Γ ⊢[PRAAx] R ≐ R')
    (hS : Γ ⊢[PRAAx] S ≐ S') (hz : Γ ⊢[PRAAx] z ≐ z') (hh : Γ ⊢[PRAAx] h ≐ h')
    (hi : Γ ⊢[PRAAx] i ≐ i') :
    Γ ⊢[PRAAx] qmul (radiusPoint R S) (segPoint z h i) ≐ qmul (radiusPoint R' S') (segPoint z' h' i') := by
  ipra_congr (qmul (radiusPoint (var 0) (var 1)) (segPoint (var 2) (var 3) (var 4)) : PTm 5)
    with [hR, hS, hz, hh, hi]

theorem length_congr {P P' : PTm n} (h : Γ ⊢[PRAAx] P ≐ P') : Γ ⊢[PRAAx] length P ≐ length P' := by
  ipra_congr (length (var 0) : PTm 1) with [h] using [subst_length]

theorem log_deriv_congr {P P' w w' : PTm n} (hP : Γ ⊢[PRAAx] P ≐ P') (hw : Γ ⊢[PRAAx] w ≐ w') :
    Γ ⊢[PRAAx] logDeriv P w ≐ logDeriv P' w' := by
  ipra_congr (logDeriv (var 0) (var 1) : PTm 2) with [hP, hw]

/-- A disk cap passes along equations of the table and of the radius. -/
theorem cap_congr {P P' R R' S S' M D : PTm n} (hP : Γ ⊢[PRAAx] P ≐ P') (hR : Γ ⊢[PRAAx] R ≐ R')
    (hS : Γ ⊢[PRAAx] S ≐ S') (cap : Γ ⊢[PRAAx] diskCap P R S M D) :
    Γ ⊢[PRAAx] diskCap P' R' S' M D := by
  unfold diskCap
  ipra_enter [hw] with [hP, hR, hS, cap] using [subst_diskCap]
  exact bound_congr (evaluate_congr hP (.eqRefl _)) (.eqRefl _) (.eqRefl _)
    (disk_cap_at _ _ _ _ _ _ cap (bound_congr (.eqRefl _) hR.eqSymm hS.eqSymm hw))

end Congruence

/-! ### The search for terms of the context -/

section Search

variable {k : ℕ} {Γ : List (Fm PTm (k+1))}

/-- The search index of the walk, for a table and a segment given by terms of the context. -/
def foundIndex (T d R S thr z0 h N : PTm (k+1)) : PTm (k+1) :=
  largeIndex (capTable (packed T) (packed d) (packed R) (packed S)) (packed thr)
    (segment (packed z0) (packed h)) N (datum k)

/-- **The large-value search for terms of the context.** See the module documentation. -/
theorem large_log_deriv_terms (T d R S thr z0 h M p a b c u v N e f r s : PTm (k+1))
    (hP : Γ ⊢[PRAAx] length T ≐ succ d)
    (hR : Γ ⊢[PRAAx] le one R) (hS : Γ ⊢[PRAAx] le one S)
    (cap : Γ ⊢[PRAAx] diskCap T R S M one)
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v) (hc : Γ ⊢[PRAAx] le one c)
    (hb : Γ ⊢[PRAAx] le one b) (hf : Γ ⊢[PRAAx] le one f) (hs : Γ ⊢[PRAAx] le one s)
    (hρ : Γ ⊢[PRAAx] le (r*succ p) (p*s))
    (inside0 : Γ ⊢[PRAAx] bounded (segPoint z0 h zero) r s)
    (insideN : Γ ⊢[PRAAx] bounded (segPoint z0 h N) r s)
    (hh : Γ ⊢[PRAAx] bounded h a b)
    (start : Γ ⊢[PRAAx] lower (evaluate T (walkPoint R S z0 h zero)) u v)
    (small : Γ ⊢[PRAAx] bounded (evaluate T (walkPoint R S z0 h N)) e f)
    (gap : Γ ⊢[PRAAx] lt (e*(v*pw (succ (succ c)) N)) (u*pw c N*f))
    (slopePay : Γ ⊢[PRAAx] le (a*thr*succ (succ c)) b)
    (remainderPay : Γ ⊢[PRAAx]
      le (a*(M*succ p*succ p*a*succ p)*(v*succ (succ c))*pw (succ (succ c)) N)
        (u*(b*b)*pw c N)) :
    Γ ⊢[PRAAx] lt (foundIndex T d R S thr z0 h N) N ⋏
      (lower (evaluate T (walkPoint R S z0 h (foundIndex T d R S thr z0 h N)))
          (u*pw c N) (v*pw (succ (succ c)) N) ⋏
        (lower (logDeriv T (walkPoint R S z0 h (foundIndex T d R S thr z0 h N))) (S*thr) (R*one) ⋏
          bounded (walkPoint R S z0 h (foundIndex T d R S thr z0 h N)) (R*p) (S*succ p))) := by
  have eT := packed_at (Γ := Γ) T
  have ed := packed_at (Γ := Γ) d
  have eR := packed_at (Γ := Γ) R
  have eS := packed_at (Γ := Γ) S
  have et := packed_at (Γ := Γ) thr
  have ez := packed_at (Γ := Γ) z0
  have eh := packed_at (Γ := Γ) h
  have res := large_log_deriv_of_cap (packed T) (packed d) (packed R) (packed S) (packed thr)
    (packed z0) (packed h) M p a b c u v N e f r s (datum k)
    ((length_congr eT).eqTrans (hP.eqTrans (congrSucc ed.eqSymm)))
    (le_congr (.eqRefl _) eR.eqSymm hR) (le_congr (.eqRefl _) eS.eqSymm hS)
    (cap_congr eT.eqSymm eR.eqSymm eS.eqSymm cap)
    hu hv hc hb hf hs hρ
    (bound_congr (seg_congr ez.eqSymm eh.eqSymm (.eqRefl zero)) (.eqRefl _) (.eqRefl _) inside0)
    (bound_congr (seg_congr ez.eqSymm eh.eqSymm (.eqRefl N)) (.eqRefl _) (.eqRefl _) insideN)
    (bound_congr eh.eqSymm (.eqRefl _) (.eqRefl _) hh)
    (lower_congr (evaluate_congr eT.eqSymm
      (walk_congr eR.eqSymm eS.eqSymm ez.eqSymm eh.eqSymm (.eqRefl zero))) (.eqRefl _) (.eqRefl _) start)
    (bound_congr (evaluate_congr eT.eqSymm
      (walk_congr eR.eqSymm eS.eqSymm ez.eqSymm eh.eqSymm (.eqRefl N))) (.eqRefl _) (.eqRefl _) small)
    gap
    (le_congr (congrMul (congrMul (.eqRefl a) et.eqSymm) (.eqRefl _)) (.eqRefl b) slopePay)
    remainderPay
  have back := walk_congr eR eS ez eh (Prf.eqRefl (Γ := Γ) (foundIndex T d R S thr z0 h N))
  exact .andI res.andE₁
    (.andI (lower_congr (evaluate_congr eT back) (.eqRefl _) (.eqRefl _) res.andE₂.andE₁)
      (.andI (lower_congr (log_deriv_congr eT back) (congrMul eS et) (congrMul eR (.eqRefl one))
          res.andE₂.andE₂.andE₁)
        (bound_congr back (congrMul eR (.eqRefl p)) (congrMul eS (.eqRefl (succ p)))
          res.andE₂.andE₂.andE₂)))

#print axioms packed_at
#print axioms large_log_deriv_terms

end Search

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLargeValuePacking
