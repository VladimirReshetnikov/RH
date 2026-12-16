import IPRADerivations.Combinatorics.WeightedTests.SpreadWeightedFibers
import IPRADerivations.Combinatorics.WeightedTests.SpreadReciprocalWeights

/-! # Transport of reciprocal weights along a bounded-to-one map

Projection keeps the label and may decrease the divisor. Compare
complementary products before summing over the inverse images.
The cleared inequality needs no division or positivity assumptions. -/

set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers count column_at subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag d p label δ : PTm 2} {N M x y D i h : PTm n}

def projects (tag d p label δ : PTm 2) (N M x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let a := inst2 p (var 0) (Syn.shift x)
    lt a (Syn.shift M) ⋏
    (inst2 tag (var 0) (Syn.shift x) ≐ inst2 label a (Syn.shift y)) ⋏
    le (inst2 δ a (Syn.shift y)) (inst2 d (var 0) (Syn.shift x)))

def multiplicity (p label : PTm 2) (N M x y j D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    (inst2 label (var 0) (Syn.shift y) ≐ Syn.shift j) ⟶ le (count p (Syn.shift N) (var 0) (Syn.shift x)) (Syn.shift D))

ipra_subst projects [Syn.shift_subst,Syn.subst_shift]
ipra_subst multiplicity [Syn.shift_subst,Syn.subst_shift]

theorem projects_at (proj : Γ ⊢[PRAAx] projects tag d p label δ N M x y)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 p i x) M ⋏
      (inst2 tag i x ≐ inst2 label (inst2 p i x) y) ⋏ le (inst2 δ (inst2 p i x) y) (inst2 d i x) := by
  ipra_elim proj at i with [hi] using [projects]

theorem multiplicity_at {j : PTm n} (cap : Γ ⊢[PRAAx] multiplicity p label N M x y j D) (hh : Γ ⊢[PRAAx] lt h M)
    (same : Γ ⊢[PRAAx] inst2 label h y ≐ j) :
    Γ ⊢[PRAAx] le (count p N h x) D := by
  ipra_elim cap at h with [hh,same] using [multiplicity,subst_count]

theorem reciprocal_comparison (hi : Γ ⊢[PRAAx] lt i N) (hh : Γ ⊢[PRAAx] lt h M)
    (hd : Γ ⊢[PRAAx] le (inst2 δ h y) (inst2 d i x)) :
    Γ ⊢[PRAAx] le (denominator δ M y * inst2 (reciprocal d) i (pairT N x))
      (denominator d N x * inst2 (reciprocal δ) h (pairT M y)) := by
  ipra_rw [reciprocal_mul δ y hh,reciprocal_mul d x hi]
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right
    (inst2 (reciprocal d) i (pairT N x) * inst2 (reciprocal δ) h (pairT M y)) hd)

private theorem transport_member (j : PTm n) (proj : Γ ⊢[PRAAx] projects tag d p label δ N M x y)
    (hi : Γ ⊢[PRAAx] lt i N) (hh : Γ ⊢[PRAAx] lt h M) :
    Γ ⊢[PRAAx] le (denominator δ M y *
      inst2 (cell p (cell tag (reciprocal d))) i (pairT h (pairT x (pairT j (pairT x (pairT N x))))))
      (eqb (inst2 p i x) h * (denominator d N x *
        inst2 (cell label (reciprocal δ)) h (pairT j (pairT y (pairT M y))))) := by
  refine le_congr (congrMul (.eqRefl _) (cell_at p _ _ _ _ _).eqSymm)
    (congrMul (.eqRefl _) (congrMul (.eqRefl _) (cell_at label _ _ _ _ _).eqSymm)) ?_
  refine le_congr (congrMul (.eqRefl _) (congrMul (.eqRefl _) (cell_at tag _ _ _ _ _).eqSymm))
    (.eqRefl _) ?_
  ipra_rcases eq_or_ne (inst2 p i x) h as hit | miss with [proj,hi,hh]
  · have a := (projects_at proj hi).andE₂
    ipra_rw [hit] at a using [subst_inst2]
    ipra_rw [eqb_of_eq hit,one_mul,one_mul,a.andE₁]
    exact le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_left (eqb (inst2 label h y) j) (reciprocal_comparison hi hh a.andE₂))
  · ipra_rw [eqb_of_ne miss,zero_mul,mul_zero]
    exact zero_le _

private theorem weighted_sum {F G : PTm 2} {a b : PTm n}
    (test : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift a * inst2 F (var 0) (Syn.shift x))
        (Syn.shift b * inst2 G (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (a * ap2 (sumF F) N x) (b * ap2 (sumF G) N y) := by
  ipra_sum_lin on N [hi]
  exact test.allOpen.wk.impE hi

private theorem transport_fiber (j : PTm n) (proj : Γ ⊢[PRAAx] projects tag d p label δ N M x y)
    (hh : Γ ⊢[PRAAx] lt h M) :
    Γ ⊢[PRAAx] le (denominator δ M y *
      mass p (cell tag (reciprocal d)) N h x (pairT j (pairT x (pairT N x))))
      (count p N h x * (denominator d N x *
        inst2 (cell label (reciprocal δ)) h (pairT j (pairT y (pairT M y))))) := by
  unfold mass count
  refine le_congr (.eqRefl _) (mul_comm _ _) (weighted_sum ?_)
  ipra_enter [hi] with [proj,hh] using [subst_projects,subst_denominator,subst_inst2]
  exact le_congr (.eqRefl _) ((mul_comm _ _).eqTrans
    (congrMul (.eqRefl _) (column_at _ _ _ _).eqSymm)) (transport_member _ proj hi hh)

theorem transport_mass (j : PTm n) (proj : Γ ⊢[PRAAx] projects tag d p label δ N M x y)
    (cap : Γ ⊢[PRAAx] multiplicity p label N M x y j D) :
    Γ ⊢[PRAAx] le (denominator δ M y * mass tag (reciprocal d) N j x (pairT N x))
      (denominator d N x * D * mass label (reciprocal δ) M j y (pairT M y)) := by
  have cover : Γ ⊢[PRAAx] covers p N M x := by
    unfold covers
    ipra_enter [hi]
    exact (proj.allOpen.wk.impE hi).andE₁
  unfold mass
  refine le_congr (congrMul (.eqRefl _) (partition p _ N M x _ cover)) (.eqRefl _) ?_
  apply weighted_sum
  ipra_enter [hh] with [proj,cap] using [subst_projects,subst_multiplicity,subst_denominator]
  refine le_congr (congrMul (.eqRefl _) (body_at _ _ _ _ _ _).eqSymm) (.eqRefl _) ?_
  refine le_trans (transport_fiber _ proj hh) ?_
  ipra_rcases eq_or_ne (inst2 label (var 0) (Syn.shift y)) (Syn.shift j) as same | miss with [cap,hh]
  · exact le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right _ (multiplicity_at cap hh same))
  · have z := (cell_at label (reciprocal δ) _ _ _ (pairT (Syn.shift M) (Syn.shift y))).eqTrans
      ((congrMul (eqb_of_ne miss) (.eqRefl _)).eqTrans (zero_mul _))
    refine le_congr (Prf.eqSymm ?_) (.eqRefl _) (zero_le _)
    exact (congrMul (.eqRefl _) ((congrMul (.eqRefl _) z).eqTrans (mul_zero _))).eqTrans (mul_zero _)

#print axioms reciprocal_comparison
#print axioms transport_mass

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
