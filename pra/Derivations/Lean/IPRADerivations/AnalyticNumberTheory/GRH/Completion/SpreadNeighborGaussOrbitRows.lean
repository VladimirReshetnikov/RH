import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRadius

/-! A translated scalar cycle agrees to 2/W per position with a fixed
unit phase times the additive cycle. Both use the same frozen clock. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open SpreadNeighborSeries (cycleBody cycle_at orbitData subst_orbitData)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open CharacterAdditiveCycleCancellation (body data)
open CharacterRootObservation (subst_rootSample rootSample)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def entry (Q W : PTm 1) : PTm 2 := rounded (inst1 Q (var 1)) (inst1 W (var 1)) (var 0)

theorem entry_at (Q W : PTm 1) (a x : PTm n) :
    inst2 (entry Q W) a x = rounded (inst1 Q x) (inst1 W x) a := by
  change Syn.subst ![a,x] (entry Q W) = _
  simp only [entry,subst_rounded,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem additive_at (p q α j : PTm n) :
    Γ ⊢[PRAAx] inst2 body j (data p q α) ≐ rootSample p q (rem (j*α) q) := by
  simp only [body,inst2,data,subst_rootSample,subst_fstT,subst_sndT,subst_ap2,PTm.subst_mul,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have ht := snd_pair (Γ := Γ) p (pairT q α)
  have hq := (congrFst ht).eqTrans (fst_pair q α)
  have hk := (congrSnd ht).eqTrans (snd_pair q α)
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair p (pairT q α),hq,congrAp2 remF
      ((congrMul hk (.eqRefl j)).eqTrans (mul_comm α j)) hq]

theorem orbit_row (Q W : PTm 1) (α a j x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (inst1 Q x)) (hw : Γ ⊢[PRAAx] le one (inst1 W x))
    (ha : Γ ⊢[PRAAx] lt a (inst1 Q x)) :
    let q := inst1 Q x
    let w := inst1 W x
    Γ ⊢[PRAAx] distanceBounded
      (inst2 (multiplyBody body) j (pairT (sample q w a) (data (clock q w) q α)))
      (inst2 (cycleBody (entry Q W)) j (orbitData q α a x)) two w := by
  intro q w
  have p := Common.pos_of_one_le hq
  have ht := (div_mod_at (x := j*α) p).andE₂
  have hs := (div_mod_at (x := a+rem (j*α) q) p).andE₂
  have m := multiply q w a _ hq hw ha ht
  have d := distance_triangle_same _ _ _ _ _ _ hw m (close q w _ hq hw hs)
  have l := (multiply_body_at (Γ := Γ) body (sample q w a) j (data (clock q w) q α)).eqTrans
    (qmul_congr (.eqRefl _) (additive_at _ _ _ _))
  have r := cycle_at (Γ := Γ) (entry Q W) q α a j x
  rw [entry_at] at r
  refine distance_congr l.eqSymm (Prf.eqTrans ?_ r.eqSymm) (by ipra_ring) (.eqRefl _) d
  have hr : Γ ⊢[PRAAx] rem (a+rem (j*α) q) q ≐ rem (a+j*α) q :=
    rem_add_congr p (.eqRefl _) (Division.rem_idempotent p)
  ipra_congr (rounded (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl q,.eqRefl w,hr]

#print axioms orbit_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable
