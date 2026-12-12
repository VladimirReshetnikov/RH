import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiIndex
import IPRADerivations.Core.OrderTactics

/-! The signed Jacobi modes leave the bounded central interval at a
rate independent of the input torsion numerator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiWaveRange

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder euclidean)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_neg zabs_scale zabs_tri)
open TerminalVacuumJacobiIndex (mode stepIndex)
open TerminalVacuumJacobiSummand (wave halfIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private def centeredOffset (N : PTm n) (b : ZT n) := N+two*remainder b N

private theorem wave_centered (back : Bool) (N j : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ZT.eq (wave N b (mode back N b j))
      (ZT.ofNat (centeredOffset N b)+ZT.ofNat (two*N)*stepIndex back j) := by
  apply ZT.derive
  have read := ZT.toZ_eq (euclidean b N hN).andE₁
  simp only [wave,halfIndex,mode,centeredOffset,ZT.toZ_ofNat,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_neg] at read ⊢
  ipra_simps
  linear_combination 2*read

/-- At an index (j≥2), either signed term is at spatial distance
at least (j-1) from the origin. This is the guard for the existing
original Gaussian reciprocal-square decay. -/
theorem lower_argument (back : Bool) (N j : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hj : Γ ⊢[PRAAx] le two j) :
    Γ ⊢[PRAAx] le (pred j*(two*N)) (zabs (wave N b (mode back N b j))) := by
  let P := two*N
  let A := centeredOffset N b
  let k := pred j
  have predRead : Γ ⊢[PRAAx] succ k ≐ j :=
    (Common.pos_of_one_le' j (le_trans Common.one_le_two hj)).eqSymm
  have form := wave_centered back N j b hN
  cases back
  · have row : Γ ⊢[PRAAx] zabs (wave N b (mode false N b j)) ≐ A+P*j := by
      refine (zabs_congr (ZT.toZ_eq form)).eqTrans ((zabs_congr ?_).eqTrans (zabs_ofNat _))
      simp only [A,P,stepIndex,Bool.false_eq_true,if_false,ZT.toZ_ofNat,ZT.toZ_mul,ZT.toZ_add]
      ipra_simps
    have lower := mul_le_mul_left P (le_congr (.eqRefl k) predRead (le_succ_self k))
    exact le_congr (mul_comm P k) row.eqSymm (le_trans lower (le_add_left _ _))
  · let B := P*succ j
    have hA : Γ ⊢[PRAAx] le A (two*P) := by
      have small := le_of_lt (euclidean b N hN).andE₂
      unfold A centeredOffset P
      ipra_le 2*sl small+𝔞 N
    have grow : Γ ⊢[PRAAx] le (k*P+A) B := by
      have e : Γ ⊢[PRAAx] k*P+two*P ≐ B := by
        exact (show Γ ⊢[PRAAx] k*P+two*P ≐ P*succ (succ k) by ipra_ring).eqTrans
          (congrMul (.eqRefl P) (congrSucc predRead))
      exact le_congr (.eqRefl _) e (add_le_add_left _ hA)
    have fit : Γ ⊢[PRAAx] le A B := le_trans (le_add_left _ _) grow
    have read : Γ ⊢[PRAAx] zabs (wave N b (mode true N b j)) ≐ monus B A := by
      have e : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat A+ZT.ofNat P*stepIndex true j)
          (-(ZT.ofNat (monus B A))) := by
        simp only [stepIndex,if_true]
        unfold B at *
        ipra_lc -natEq (eq_add_of_le fit)
      exact (zabs_congr (ZT.toZ_eq form)).eqTrans
        ((zabs_congr (ZT.toZ_eq e)).eqTrans ((zabs_neg _).eqTrans (zabs_ofNat _)))
    have rest : Γ ⊢[PRAAx] le (k*P) (monus B A) := le_of_add_le_add_right
      (le_congr (.eqRefl _) ((eq_add_of_le fit).eqTrans (add_comm _ _)) grow)
    exact le_congr (.eqRefl _) read.eqSymm rest

/-- Centering also gives a uniform upper spatial argument. It depends
on the row index, independently of the signed torsion coordinates. -/
theorem upper_argument (back : Bool) (N j : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (zabs (wave N b (mode back N b j))) ((two*N)*(j+num 3)) := by
  let P := two*N
  let A := centeredOffset N b
  let k := stepIndex back j
  have top : Γ ⊢[PRAAx] le A (two*P) := by
    have small := le_of_lt (euclidean b N hN).andE₂
    unfold A centeredOffset P
    ipra_le 2*sl small+𝔞 N
  have step : Γ ⊢[PRAAx] le (zabs k) (succ j) := by
    cases back
    · exact le_congr (zabs_ofNat j).eqSymm (.eqRefl _) (le_succ_self j)
    · exact le_congr ((zabs_neg (ZT.ofNat (succ j))).eqTrans (zabs_ofNat (succ j))).eqSymm
        (.eqRefl _) (le_refl (succ j))
  have e := ZT.toZ_eq (wave_centered (Γ := Γ) back N j b hN)
  rw [ZT.toZ_add] at e
  have r := zabs_tri e
  have rr := le_congr (.eqRefl _) (congrAdd (zabs_ofNat A) (zabs_scale P k)) r
  have rhs : Γ ⊢[PRAAx] le (A+P*zabs k) (P*(j+num 3)) := by
    ipra_le sl top+𝔞 P*sl step
  exact le_trans rr rhs

#print axioms lower_argument
#print axioms upper_argument

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiWaveRange
