import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiAddressedWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCentredModes
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! When the quotient advances by one, the two finite Jacobi windows
share every mode except one at each end. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCentreShift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient subst_quotient)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open TerminalVacuumJacobiAddressedWindow (arm arm_at data subst_data split window own)
open TerminalVacuumJacobiCentredModes (sample_congr)
open TerminalVacuumJacobiGaugeSamples (holomorphicSample)
open TerminalVacuumJacobiGaugeWindow (holomorphicWindow)
open TerminalVacuumJacobiIndex (mode stepIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem positive_at (N j : PTm n) (O O' : ZT n)
    (next : Γ ⊢[PRAAx] ZT.eq (quotient O' N) (quotient O N+ZT.ofNat one)) :
    Γ ⊢[PRAAx] ZT.eq (mode false N O j) (mode false N O' (succ j)) := by
  have e := ZT.toZ_eq next
  apply ZT.derive
  simp only [mode,stepIndex,Bool.false_eq_true,if_false,ZT.toZ_add,ZT.toZ_neg,ZT.toZ_ofNat] at e ⊢
  ipra_simps
  linear_combination e

theorem negative_at (N j : PTm n) (O O' : ZT n)
    (next : Γ ⊢[PRAAx] ZT.eq (quotient O' N) (quotient O N+ZT.ofNat one)) :
    Γ ⊢[PRAAx] ZT.eq (mode true N O (succ j)) (mode true N O' j) := by
  have e := ZT.toZ_eq next
  apply ZT.derive
  simp only [mode,stepIndex,if_true,ZT.toZ_add,ZT.toZ_neg,ZT.toZ_ofNat] at e ⊢
  ipra_simps
  linear_combination e

private theorem middle_at (N : PTm n) (O O' : ZT n)
    (next : Γ ⊢[PRAAx] ZT.eq (quotient O' N) (quotient O N+ZT.ofNat one)) :
    Γ ⊢[PRAAx] ZT.eq (mode true N O zero) (mode false N O' zero) := by
  have e := ZT.toZ_eq next
  apply ZT.derive
  simp only [mode,stepIndex,Bool.false_eq_true,if_false,if_true,ZT.toZ_add,ZT.toZ_neg,ZT.toZ_ofNat] at e ⊢
  ipra_simps
  linear_combination e

private theorem positive_sum (p q N c e H K : PTm n) (a b O O' : ZT n)
    (hN : Γ ⊢[PRAAx] le one N)
    (next : Γ ⊢[PRAAx] ZT.eq (quotient O' N) (quotient O N+ZT.ofNat one)) :
    Γ ⊢[PRAAx] sum (arm false) K (data p q N c e H a b O) ≐
      sum (shiftBody (arm false)) K (data p q N c e H a b O') := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hj] with [hN,next] using [subst_data,ZT.subst_eq,subst_quotient,ZT.subst_add,ZT.subst_ofNat]
  ipra_scope j sh Δ
  rw [inst2_shiftBody]
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  have eq := positive_at (Γ := Δ) (sh N) j (w O) (w O') next
  exact (arm_at false (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) j (w a) (w b) (w O)).eqTrans
    ((sample_congr (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (w a) (w b) _ _ hN eq).eqTrans
      (arm_at false (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (succ j) (w a) (w b) (w O')).eqSymm)

private theorem negative_sum (p q N c e H M : PTm n) (a b O O' : ZT n)
    (hN : Γ ⊢[PRAAx] le one N)
    (next : Γ ⊢[PRAAx] ZT.eq (quotient O' N) (quotient O N+ZT.ofNat one)) :
    Γ ⊢[PRAAx] sum (shiftBody (arm true)) M (data p q N c e H a b O) ≐
      sum (arm true) M (data p q N c e H a b O') := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hj] with [hN,next] using [subst_data,ZT.subst_eq,subst_quotient,ZT.subst_add,ZT.subst_ofNat]
  ipra_scope j sh Δ
  rw [inst2_shiftBody]
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  have eq := negative_at (Γ := Δ) (sh N) j (w O) (w O') next
  exact (arm_at true (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (succ j) (w a) (w b) (w O)).eqTrans
    ((sample_congr (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (w a) (w b) _ _ hN eq).eqTrans
      (arm_at true (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) j (w a) (w b) (w O')).eqSymm)

private theorem fold_cancel (P F B D R L : PTm n) (e : Γ ⊢[PRAAx] qadd P R ≐ qadd D F) :
    Γ ⊢[PRAAx] qsub (qadd P (qadd B L)) (qadd F (qadd D B)) ≐ qsub L R := by
  ipra_gauss_eq with [e]

/-- The sample at the advanced center minus the sample at the earlier center is
exactly the incoming negative mode minus the outgoing positive mode. -/
theorem difference_at (p q N c e H M : PTm n) (a b O O' : ZT n)
    (hN : Γ ⊢[PRAAx] le one N)
    (next : Γ ⊢[PRAAx] ZT.eq (quotient O' N) (quotient O N+ZT.ofNat one)) :
    Γ ⊢[PRAAx] qsub (window p q N c e H (succ M) a b O')
        (window p q N c e H (succ M) a b O) ≐
      qsub (holomorphicSample p q N c e H a b (mode true N O' M))
        (holomorphicSample p q N c e H a b (mode false N O' (succ M))) := by
  let K := succ M
  let x := data p q N c e H a b O
  let y := data p q N c e H a b O'
  let P := arm false
  let Q := arm true
  let head := inst2 P zero y
  let back := sum Q M y
  let L := inst2 Q M y
  let R := inst2 P K y
  have pf := positive_sum p q N c e H K a b O O' hN next
  have nf := negative_sum p q N c e H M a b O O' hN next
  have mid : Γ ⊢[PRAAx] inst2 Q zero x ≐ head :=
    (arm_at true p q N c e H zero a b O).eqTrans
      ((sample_congr p q N c e H a b _ _ hN (middle_at N O O' next)).eqTrans
        (arm_at false p q N c e H zero a b O').eqSymm)
  have transportBack := (GaussianRationalFiniteSum.sum_shift_first Q M x).eqTrans (qadd_congr mid nf)
  have fixed := (split p q N c e H K a b O).eqTrans (qadd_congr pf transportBack)
  have actual := (split (Γ := Γ) p q N c e H K a b O').eqTrans
    (qadd_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_succ Q M y))
  have ends : Γ ⊢[PRAAx] qadd (sum P K y) R ≐ qadd head (sum (shiftBody P) K y) :=
    (GaussianRationalFiniteSum.sum_succ P K y).eqSymm.eqTrans (GaussianRationalFiniteSum.sum_shift_first P K y)
  exact (qsub_congr actual fixed).eqTrans ((fold_cancel _ _ back head R L ends).eqTrans
    (qsub_congr (arm_at true p q N c e H M a b O') (arm_at false p q N c e H K a b O')))

/-- The actual recentered sample minus the fixed-address sample is
exactly the incoming negative mode minus the outgoing positive mode. -/
theorem difference (p q N c e H M : PTm n) (a b O : ZT n)
    (hN : Γ ⊢[PRAAx] le one N)
    (next : Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient O N+ZT.ofNat one)) :
    Γ ⊢[PRAAx] qsub (holomorphicWindow p q N c e H (succ M) a b)
        (window p q N c e H (succ M) a b O) ≐
      qsub (holomorphicSample p q N c e H a b (mode true N b M))
        (holomorphicSample p q N c e H a b (mode false N b (succ M))) := by
  exact (qsub_congr (own p q N c e H (succ M) a b).eqSymm (.eqRefl _)).eqTrans
    (difference_at p q N c e H M a b O b hN next)

private theorem reverse_difference (X Y L R : PTm n) (h : Γ ⊢[PRAAx] qsub Y X ≐ qsub L R) :
    Γ ⊢[PRAAx] qsub X Y ≐ qsub R L := by
  ipra_gauss_eq with [h]

/-- The reverse change of center also exchanges exactly two high
modes, identified at their actual later addresses. -/
theorem difference_down (p q N c e H M : PTm n) (a b O : ZT n)
    (hN : Γ ⊢[PRAAx] le one N)
    (next : Γ ⊢[PRAAx] ZT.eq (quotient O N) (quotient b N+ZT.ofNat one)) :
    Γ ⊢[PRAAx] qsub (holomorphicWindow p q N c e H (succ M) a b)
        (window p q N c e H (succ M) a b O) ≐
      qsub (holomorphicSample p q N c e H a b (mode false N b M))
        (holomorphicSample p q N c e H a b (mode true N b (succ M))) := by
  have seam := reverse_difference _ _ _ _ (difference_at p q N c e H M a b b O hN next)
  have pos := sample_congr p q N c e H a b _ _ hN (positive_at N M b O next)
  have neg := sample_congr p q N c e H a b _ _ hN (negative_at N M b O next)
  exact (qsub_congr (own p q N c e H (succ M) a b).eqSymm (.eqRefl _)).eqTrans
    (seam.eqTrans (qsub_congr pos.eqSymm neg.eqSymm))

#print axioms positive_at
#print axioms negative_at
#print axioms difference_at
#print axioms difference
#print axioms difference_down

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCentreShift
