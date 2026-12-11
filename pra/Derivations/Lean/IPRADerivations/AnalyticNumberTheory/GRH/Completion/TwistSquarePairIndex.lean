import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquarePairBox
import IPRADerivations.AnalyticNumberTheory.Riemann.ZeroTest

/-! The bounded partial bijection used to reindex the square branch.
A target address is accepted by the inverse only if it reads back a
source index whose forward address reproduces that target. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarePairIndex

open_ipra
open TwistOddPartSquareTest (pairRoot squarePairBit)
open TwistSquarePairBox (boxSize boxAddress leftRead rightRead accepted_box_address)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ZeroTest
  (selectAt selectAt_of_eq_zero selectAt_of_eq_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairSize (N : PTm n) : PTm n := N*N
def leftIndex (N i : PTm n) : PTm n := succ (quo i N)
def rightIndex (N i : PTm n) : PTm n := succ (rem i N)
def squareBit (N i : PTm n) : PTm n := squarePairBit (leftIndex N i) (rightIndex N i)

def forward (N i : PTm n) : PTm n :=
  selectAt (squareBit N i) (boxSize N) (boxAddress N (leftIndex N i) (rightIndex N i))

private def candidate (N j : PTm n) : PTm n :=
  pred (leftRead (two*N) j)*N+pred (rightRead (two*N) j)

def backward (N j : PTm n) : PTm n :=
  selectAt (eqb (forward N (candidate N j)) j) (pairSize N) (candidate N j)

ipra_subst pairSize
ipra_subst leftIndex
ipra_subst rightIndex
ipra_subst squareBit [TwistSquarePairBox.subst_squarePairBit]
ipra_subst forward [TwistSquarePairBox.subst_boxSize, TwistSquarePairBox.subst_boxAddress]
ipra_subst candidate [TwistSquarePairBox.subst_leftRead, TwistSquarePairBox.subst_rightRead]
ipra_subst backward

theorem square_cases (N i : PTm n) :
    Γ ⊢[PRAAx] (squareBit N i ≐ one) ⋎ (squareBit N i ≐ zero) := by
  let a := leftIndex N i
  let b := rightIndex N i
  exact .orE (eq_or_ne (TwistOddPartSquare.oddPart (a*b)) (pairRoot a b*pairRoot a b))
    (.orI₁ (eqb_of_eq Prf.hyp0)) (.orI₂ (eqb_of_ne Prf.hyp0))

theorem forward_absent (N i : PTm n) (h : Γ ⊢[PRAAx] squareBit N i ≐ zero) :
    Γ ⊢[PRAAx] forward N i ≐ boxSize N := selectAt_of_eq_zero _ _ h

theorem forward_present (N i : PTm n) (h : Γ ⊢[PRAAx] squareBit N i ≐ one) :
    Γ ⊢[PRAAx] forward N i ≐ boxAddress N (leftIndex N i) (rightIndex N i) :=
  selectAt_of_eq_succ _ _ h

theorem forward_address (N i : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hi : Γ ⊢[PRAAx] lt i (pairSize N)) (h : Γ ⊢[PRAAx] squareBit N i ≐ one) :
    let a := leftIndex N i
    let b := rightIndex N i
    let j := boxAddress N a b
    let B := two*N
    let w := TwistSquarePairBox.commonAt B j*TwistSquarePairBox.leftAt B j*TwistSquarePairBox.rightAt B j
    Γ ⊢[PRAAx] lt j (boxSize N) ⋏ (leftRead B j ≐ a) ⋏ (rightRead B j ≐ b) ⋏
      (TwistSquarePairBox.scaleAt B j*(a*b) ≐ w*w) := by
  have d := Common.pos_of_one_le hN
  exact accepted_box_address N _ _ (Common.one_le_succ _) (Common.one_le_succ _)
    (Division.quo_lt_of_lt_mul d hi) (div_mod_at (x := i) d).andE₂ h

private theorem candidate_read (N i j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (left : Γ ⊢[PRAAx] leftRead (two*N) j ≐ leftIndex N i)
    (right : Γ ⊢[PRAAx] rightRead (two*N) j ≐ rightIndex N i) :
    Γ ⊢[PRAAx] candidate N j ≐ i := by
  have q := (congrPred left).eqTrans (pred_succ (quo i N))
  have r := (congrPred right).eqTrans (pred_succ (rem i N))
  have div := div_mod_at (x := i) (Common.pos_of_one_le hN)
  exact (congrAdd (congrMul q (.eqRefl N)) r).eqTrans
    ((congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans div.andE₁.eqSymm)

/-- The forward and inverse agree on precisely the square branch and
its image, with rejected addresses outside the respective boxes. -/
theorem inverse_iff (N i j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hi : Γ ⊢[PRAAx] lt i (pairSize N)) (hj : Γ ⊢[PRAAx] lt j (boxSize N)) :
    Γ ⊢[PRAAx] Fm.iff (forward N i ≐ j) (backward N j ≐ i) := by
  refine .andI ?_ ?_
  · ipra_enter [edge] with [hN, hi, hj]
    ipra_cases (square_cases (Γ := _) N i) as [accepted, rejected] with [edge, hN, hi, hj]
    · let Δ := (squareBit N i ≐ one) :: (forward N i ≐ j) :: Γ
      have packed := forward_address N i hN hi accepted
      have address := edge.eqSymm.eqTrans (forward_present N i accepted)
      have frame := candidate_read N i _ hN packed.andE₂.andE₁ packed.andE₂.andE₂.andE₁
      have c : Δ ⊢[PRAAx] candidate N j ≐ i := by
        have move := congrInst2 (candidate (var 0) (var 1)) (.eqRefl N) address
        exact (by simpa [inst2] using move : _ ⊢[PRAAx] candidate N j ≐
          candidate N (boxAddress N (leftIndex N i) (rightIndex N i))).eqTrans frame
      have read : Δ ⊢[PRAAx] forward N (candidate N j) ≐ j := by
        have move := congrInst2 (forward (var 0) (var 1)) (.eqRefl N) c
        exact (by simpa [inst2] using move : _ ⊢[PRAAx] forward N (candidate N j) ≐ forward N i).eqTrans edge
      exact (selectAt_of_eq_succ _ _ (eqb_of_eq read)).eqTrans c
    · exact lt_irrefl (boxSize N) _ (le_congr (congrSucc (edge.eqSymm.eqTrans
        (forward_absent N i rejected))) (.eqRefl _) hj)
  · ipra_enter [edge] with [hi]
    ipra_cases (eq_or_ne (forward N (candidate N j)) j) as [yes, no] with [edge, hi]
    · have c := (selectAt_of_eq_succ (pairSize N) (candidate N j) (eqb_of_eq yes)).eqSymm.eqTrans edge
      have move := congrInst2 (forward (var 0) (var 1)) (.eqRefl N) c.eqSymm
      exact (by simpa [inst2] using move : _ ⊢[PRAAx] forward N i ≐ forward N (candidate N j)).eqTrans yes
    · have noImage := selectAt_of_eq_zero (pairSize N) (candidate N j) (eqb_of_ne no)
      exact lt_irrefl (pairSize N) _ (le_congr (congrSucc (edge.eqSymm.eqTrans noImage)) (.eqRefl _) hi)

/-- Every occupied target is read back from an accepted pair and
reproduces its exact factor address. -/
theorem occupied_address (N j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hj : Γ ⊢[PRAAx] lt j (boxSize N))
    (inside : Γ ⊢[PRAAx] lt (backward N j) (pairSize N)) :
    let i := backward N j
    Γ ⊢[PRAAx] (squareBit N i ≐ one) ⋏
      (boxAddress N (leftIndex N i) (rightIndex N i) ≐ j) := by
  intro i
  have edge := (inverse_iff N i j hN inside hj).iffMpr (.eqRefl i)
  ipra_cases (square_cases N i) as [accepted, rejected] with [edge, hj]
  · exact .andI accepted ((forward_present N i accepted).eqSymm.eqTrans edge)
  · exact lt_irrefl (boxSize N) _ (lt_congr (edge.eqSymm.eqTrans (forward_absent N i rejected)) (.eqRefl _) hj)

/-- The packed parameter keeps the box width alongside the payload of
the summand whose square branch is being reindexed. -/
def forwardBody : PTm 2 := forward (fstT (var 1)) (var 0)
def backwardBody : PTm 2 := backward (fstT (var 1)) (var 0)

theorem forward_at (N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 forwardBody i (pairT N x) ≐ forward N i := by
  have read := congrInst2 (forward (var 0) (var 1)) (fst_pair (Γ := Γ) N x) (.eqRefl i)
  simpa [inst2, forwardBody] using read

theorem backward_at (N x j : PTm n) :
    Γ ⊢[PRAAx] inst2 backwardBody j (pairT N x) ≐ backward N j := by
  have read := congrInst2 (backward (var 0) (var 1)) (fst_pair (Γ := Γ) N x) (.eqRefl j)
  simpa [inst2, backwardBody] using read

#print axioms inverse_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarePairIndex
