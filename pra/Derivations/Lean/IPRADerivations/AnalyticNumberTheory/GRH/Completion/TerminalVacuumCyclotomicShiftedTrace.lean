import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicHornerTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumZetaCoordinate
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalRightPadding

/-! Unreduced multiplication by the conjugate generator power shifts
each exact Ramanujan exponent by the same amount. The inserted rows
sum to zero under the original coefficient trace. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicShiftedTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)
open GaussianRationalFiniteSum (sum sum_index_congr sum_canonical)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMatrixFiniteSums (sum_split sum_zero_of_terms zeroTerms)
open GaussianRationalRightPadding (pad subst_pad pad_length inside outside)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_congr qadd_congr qzero_add)
open TerminalVacuumCyclotomicEvaluation (coeffBody coefficient_at)
open TerminalVacuumCyclotomicHornerTrace (exactTrace exactBody exactTerm subst_exactTerm arithmetic subst_arithmetic)
open TerminalVacuumZetaCoordinate (exponent numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (C N P : PTm n) := pairT C (pairT N P)
ipra_subst data

private theorem body_at (C N P i : PTm n) :
    Γ ⊢[PRAAx] inst2 exactBody i (data C N P) ≐ exactTerm C N P i := by
  simp only [exactBody,inst2,subst_exactTerm,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold data
  have inner := snd_pair (Γ := Γ) C (pairT N P)
  ipra_congr (exactTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair _ _,(congrFst inner).eqTrans (fst_pair N P),(congrSnd inner).eqTrans (snd_pair N P),.eqRefl i]
    using [subst_exactTerm]

private theorem first_is_zero (C N j i : PTm n) (len : Γ ⊢[PRAAx] length C ≐ succ N)
    (hi : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] coefficient (pad C j) (N+j) i ≐ qzero := by
  unfold coefficient
  let r := monus (N+j) i
  have sumEq : Γ ⊢[PRAAx] i+r ≐ N+j := (eq_add_of_le (le_trans (le_of_lt hi) (le_add_left j N))).eqSymm
  have compare : Γ ⊢[PRAAx] le (succ N+i) (N+j) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl N) hi)
  have atLeast := le_of_add_le_add_right (le_congr (.eqRefl (succ N+i))
    (sumEq.eqSymm.eqTrans (add_comm i r)) compare)
  have width : Γ ⊢[PRAAx] succ (N+j) ≐ length C+j :=
    (by ipra_ring : Γ ⊢[PRAAx] succ (N+j) ≐ succ N+j).eqTrans (congrAdd len.eqSymm (.eqRefl j))
  have inRange : Γ ⊢[PRAAx] lt r (length C+j) :=
    lt_congr (.eqRefl _) width (Order.lt_succ_of_le (Common.monus_le_self (N+j) i))
  exact outside C j r inRange (le_congr len.eqSymm (.eqRefl _) atLeast)

private theorem later_is_source (C N j i : PTm n) (len : Γ ⊢[PRAAx] length C ≐ succ N) :
    Γ ⊢[PRAAx] coefficient (pad C j) (N+j) (j+i) ≐ coefficient C N i := by
  unfold coefficient
  have eq := (congrMonus (Γ := Γ) (.eqRefl (N+j)) (add_comm j i)).eqTrans (monus_add_add N i j)
  have hi := lt_congr (.eqRefl _) len.eqSymm (Order.lt_succ_of_le (Common.monus_le_self N i))
  exact (entry_congr (Γ := Γ) (.eqRefl (pad C j)) eq).eqTrans (inside C j (monus N i) hi)

private theorem shifted_exponent (P k i : PTm n) (hk : Γ ⊢[PRAAx] le k P) :
    Γ ⊢[PRAAx] monus P k+i ≐ exponent P k i := by
  have partSum := TerminalVacuumZetaCoordinate.exponent_read P k i hk
  have fullSum : Γ ⊢[PRAAx] (monus P k+i)+k ≐ i+P :=
    (by ipra_ring : Γ ⊢[PRAAx] (monus P k+i)+k ≐ i+(k+monus P k)).eqTrans
      (congrAdd (.eqRefl _) (eq_add_of_le hk).eqSymm)
  exact add_right_cancel (fullSum.eqTrans partSum.eqSymm)

private theorem zeta_at (C N P k i : PTm n) :
    Γ ⊢[PRAAx] inst2 (TerminalVacuumZetaCoordinate.exactBody coeffBody) i
      (TerminalVacuumZetaCoordinate.data P k (pairT C N)) ≐
      qmul (coefficient C N i) (TerminalVacuumZetaCoordinate.arithmetic P k i) := by
  ipra_eval [TerminalVacuumZetaCoordinate.exactBody,TerminalVacuumZetaCoordinate.data,
    TerminalVacuumZetaCoordinate.subst_arithmetic]

private theorem head_zero (C N P j : PTm n) (len : Γ ⊢[PRAAx] length C ≐ succ N) :
    Γ ⊢[PRAAx] sum exactBody j (data (pad C j) (N+j) P) ≐ qzero := by
  refine sum_zero_of_terms _ _ _ ?_
  unfold zeroTerms
  ipra_enter [hi] with [len] using [subst_data,subst_pad,subst_length,GaussianRationalHorner.subst_qzero]
  ipra_scope i sh Δ
  exact (body_at (pad (sh C) (sh j)) (sh N+sh j) (sh P) i).eqTrans
    ((qmul_congr (first_is_zero (sh C) (sh N) (sh j) i len hi) (.eqRefl _)).eqTrans (qmul_zero_left _))

private theorem tail_read (C N P k : PTm n) (len : Γ ⊢[PRAAx] length C ≐ succ N) (hk : Γ ⊢[PRAAx] le k P) :
    let j := monus P k
    Γ ⊢[PRAAx] sum (offB exactBody) (succ N) (pairT j (data (pad C j) (N+j) P)) ≐
      numerator coeffBody P k (succ N) (pairT C N) := by
  intro j
  ipra_qsum_congr [_hi] with [len,hk] using [j,numerator,subst_data,subst_pad,subst_length,TerminalVacuumZetaCoordinate.subst_data]
  ipra_scope i sh Δ
  let C' := sh C
  let N' := sh N
  let P' := sh P
  let k' := sh k
  let j' := monus P' k'
  have row := body_at (Γ := Δ) (pad C' j') (N'+j') P' (j'+i)
  have exponents : Δ ⊢[PRAAx] arithmetic P' (j'+i) ≐ TerminalVacuumZetaCoordinate.arithmetic P' k' i := by
    change Δ ⊢[PRAAx] arithmetic P' (j'+i) ≐ arithmetic P' (exponent P' k' i)
    ipra_congr (arithmetic (var 0) (var 1) : PTm 2)
      with [.eqRefl P',shifted_exponent P' k' i hk] using [subst_arithmetic]
  exact row.eqTrans ((qmul_congr (later_is_source C' N' j' i len) exponents).eqTrans (zeta_at C' N' P' k' i).eqSymm)

/-- The exact coefficient trace after multiplying by Y^(P−k)
is the original shifted Ramanujan numerator for conjugation. -/
theorem trace_shift (C N P k : PTm n) (len : Γ ⊢[PRAAx] length C ≐ succ N) (hk : Γ ⊢[PRAAx] le k P) :
    let j := monus P k
    Γ ⊢[PRAAx] exactTrace (pad C j) (N+j) P ≐ numerator coeffBody P k (succ N) (pairT C N) := by
  intro j
  let x := data (pad C j) (N+j) P
  exact (sum_index_congr exactBody (by ipra_ring : Γ ⊢[PRAAx] succ (N+j) ≐ j+succ N) (.eqRefl x)).eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_split exactBody j (succ N) x).eqTrans
      ((qadd_congr (head_zero C N P j len) (tail_read C N P k len hk)).eqTrans
        (qzero_add _ (sum_canonical _ _ _))))

#print axioms trace_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicShiftedTrace
