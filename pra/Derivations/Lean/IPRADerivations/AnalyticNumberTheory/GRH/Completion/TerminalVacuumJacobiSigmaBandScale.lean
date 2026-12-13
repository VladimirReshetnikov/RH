import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDoubleDescent

/-! Compute the first dyadic multiple reaching the middle third. Minimality keeps the selected multiple below two thirds even when the mesh is not divisible by three. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandScale

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open TerminalVacuumJacobiSigmaDoubleClock (times)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (euclidean remainder quotient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def level (N r : PTm n) := binaryLength (succ (quo (pred N) (num 3*r)))
def reach (N r : PTm n) := unit (level N r)*r
def middle (N r : PTm n) := le N (num 3*r) ⋏ le (num 3*r) (two*N)

private theorem bracket (N R : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le (R*quo (pred N) R) N ⋏ le N (R*succ (quo (pred N) R)) := by
  have h := div_mod_at (x := pred N) (Common.pos_of_one_le' R hR)
  have e := (Common.pos_of_one_le' N hN).eqTrans (congrSucc h.andE₁)
  exact .andI (le_congr (.eqRefl _) e.eqSymm (le_trans (le_add_right _ _) (le_succ_self _)))
    (le_congr ((by ipra_ring : Γ ⊢[PRAAx] R*quo (pred N) R+succ (rem (pred N) R) ≐
      succ (R*quo (pred N) R+rem (pred N) R)).eqTrans e.eqSymm)
      (by ipra_ring) (add_le_add_left _ h.andE₂))

private theorem previous (N R i : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hR : Γ ⊢[PRAAx] le one R)
    (hi : Γ ⊢[PRAAx] lt i (binaryLength (succ (quo (pred N) R)))) :
    Γ ⊢[PRAAx] le (R*unit i) N := by
  let x := succ (quo (pred N) R)
  refine .orE (lt_or_le (unit i) x) ?_ ?_
  · exact le_trans (mul_le_mul_left R (Order.le_of_lt_succ Prf.hyp0)) (bracket N R hN.wk hR.wk).andE₁
  · exact .botE _ ((binary_length_minimal x i hi.wk).impE Prf.hyp0)

theorem select (N r : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hr : Γ ⊢[PRAAx] le one r)
    (hs : Γ ⊢[PRAAx] le (two*r) N) :
    Γ ⊢[PRAAx] middle N (reach N r) := by
  let R := num 3*r
  let T := level N r
  let j := pred T
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_mul _ _ (by ipra_le!) hr
  have h : Γ ⊢[PRAAx] le (succ (quo (pred N) R)) (unit T) := (binary_length_correct _).andE₁
  refine .andI (le_trans (bracket N R hN hR).andE₂
    (le_congr (.eqRefl _) (by unfold R T reach; ipra_ring) (mul_le_mul_left R h))) ?_
  have upper : Γ ⊢[PRAAx] le (R*unit T) (two*N) := by
    refine .orE (zero_or_succ T) ?_ ?_
    · refine le_congr (congrMul (.eqRefl R)
        ((congrAp2 powF Prf.hyp0 (.eqRefl two)).eqTrans (pw_zero two))).eqSymm (.eqRefl _) ?_
      unfold R
      ipra_le 2*sl hs.wk+𝔞 r
    · have hi : (T ≐ succ j) :: Γ ⊢[PRAAx] lt j T :=
        le_congr (.eqRefl _) Prf.hyp0.eqSymm (le_refl (succ j))
      have p := previous N R j hN.wk hR.wk hi
      refine le_congr (congrMul (.eqRefl R)
        ((congrAp2 powF Prf.hyp0 (.eqRefl two)).eqTrans (pw_succ two j))).eqSymm (.eqRefl _) ?_
      exact le_congr (by unfold unit; ipra_ring) (mul_comm _ _) (mul_le_mul_right two p)
  exact le_congr (by unfold R T reach; ipra_ring) (.eqRefl _) upper

#print axioms select

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandScale
