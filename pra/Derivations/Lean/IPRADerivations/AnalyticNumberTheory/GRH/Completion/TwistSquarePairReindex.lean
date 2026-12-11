import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquarePairIndex
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPartialReindex

/-! Exact reindexing of the square branch at an arbitrary finite Gaussian
weight. The target box is zero on addresses not occupied by original
square pairs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarePairReindex

open_ipra
open LeanProofs.IPRA.Analysis
open TwistSquarePairBox (boxSize)
open TwistSquarePairIndex
  (pairSize squareBit forward backward forwardBody backwardBody square_cases forward_present
    forward_address inverse_iff forward_at backward_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ZeroTest (selectAt selectAt_of_eq_zero selectAt_of_eq_succ)
open GaussianRationalPartialReindex (crossed rowSupport columnSupport partial_reindex_sum)
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode recode_congr)
open GaussianRationalMonicReconstruction (recode_zero)
open GaussianRationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def squareRows (f : PTm 2) : PTm 2 :=
  selectAt (squareBit (fstT (var 1)) (var 0)) qzero (inst2 f (var 0) (sndT (var 1)))

def boxRows (f : PTm 2) : PTm 2 :=
  let N := fstT (var 1)
  let source := backward N (var 0)
  selectAt (monus (succ source) (pairSize N)) (inst2 (squareRows f) source (var 1)) qzero

private theorem singleton_vec (x : PTm n) : (fun _ : Fin 1 => x) = ![x] := by
  funext j
  fin_cases j
  rfl

private theorem square_at (f : PTm 2) (N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (squareRows f) i (pairT N x) ≐
      selectAt (squareBit N i) qzero (inst2 f i x) := by
  have read := congrInst3
    (selectAt (squareBit (var 0) (var 1)) qzero (inst2 f (var 1) (var 2)))
    (fst_pair (Γ := Γ) N x) (.eqRefl i) (snd_pair N x)
  simpa [inst2, inst3, squareRows, Syn.subst_subst, subst_vecCons, subst_vecEmpty, singleton_vec] using read

private theorem box_at (f : PTm 2) (N x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (boxRows f) j (pairT N x) ≐
      selectAt (monus (succ (backward N j)) (pairSize N))
        (inst2 (squareRows f) (backward N j) (pairT N x)) qzero := by
  have read := congrInst3
    (selectAt (monus (succ (backward (var 0) (var 1))) (pairSize (var 0)))
      (inst2 (squareRows f) (backward (var 0) (var 1)) (var 2)) qzero)
    (fst_pair (Γ := Γ) N x) (.eqRefl j) (.eqRefl (pairT N x))
  simpa [inst2, inst3, boxRows, Syn.subst_subst, subst_vecCons, subst_vecEmpty, singleton_vec] using read

/-- A box entry reads back the original square-masked row when it has
a bounded preimage. -/
theorem box_kept (f : PTm 2) (N x j : PTm n)
    (h : Γ ⊢[PRAAx] lt (backward N j) (pairSize N)) :
    Γ ⊢[PRAAx] inst2 (boxRows f) j (pairT N x) ≐
      inst2 (squareRows f) (backward N j) (pairT N x) :=
  (box_at f N x j).eqTrans (selectAt_of_eq_zero _ _ h)

theorem box_empty (f : PTm 2) (N x j : PTm n)
    (h : Γ ⊢[PRAAx] le (pairSize N) (backward N j)) :
    Γ ⊢[PRAAx] inst2 (boxRows f) j (pairT N x) ≐ qzero := by
  have miss := Common.one_le_monus_of_lt _ _ (Order.succ_le_succ h)
  exact (box_at f N x j).eqTrans (selectAt_of_eq_succ _ _ (Common.pos_of_one_le miss))

private theorem outside_is_zero (f : PTm 2) (N x i : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hi : Γ ⊢[PRAAx] lt i (pairSize N))
    (out : Γ ⊢[PRAAx] le (boxSize N) (forward N i)) :
    Γ ⊢[PRAAx] inst2 (squareRows f) i (pairT N x) ≐ qzero := by
  ipra_cases (square_cases N i) as [accepted, rejected] with [hN, hi, out]
  · have address := forward_present N i accepted
    exact lt_irrefl (boxSize N) _
      (le_trans (Order.succ_le_succ (le_congr (.eqRefl _) address out))
        (forward_address N i hN hi accepted).andE₁)
  · exact (square_at f N x i).eqTrans (selectAt_of_eq_zero _ _ rejected)

/-- The integer bridge supplies the exact crossed premise of the
finite Gaussian partial reindexer for every summand payload. -/
theorem square_crossed (N x : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossed forwardBody backwardBody (pairSize N) (boxSize N) (pairT N x) := by
  change Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (pairSize N)) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift (boxSize N))) ⟶
      Fm.iff (inst2 forwardBody (var 1) (Syn.shift (Syn.shift (pairT N x))) ≐ var 0)
        (inst2 backwardBody (var 0) (Syn.shift (Syn.shift (pairT N x))) ≐ var 1)))
  ipra_enter [hi, hj] with [hN] using [TwistSquarePairIndex.subst_pairSize, TwistSquarePairBox.subst_boxSize]
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let B := Syn.shift (Syn.shift N)
  let payload := Syn.shift (Syn.shift x)
  have exactRead := inverse_iff B i j hN hi hj
  refine .andI ?_ ?_
  · ipra_enter [edge] with [exactRead]
    have start := (forward_at B payload i).eqSymm.eqTrans edge
    exact (backward_at B payload j).eqTrans (exactRead.iffMp start)
  · ipra_enter [edge] with [exactRead]
    have start := (backward_at B payload j).eqSymm.eqTrans edge
    exact (forward_at B payload i).eqTrans (exactRead.iffMpr start)

/-- The exact finite sum of all original square rows equals the sum
over the bounded factor box with the same weight read at its inverse. -/
theorem square_reindex_sum (f : PTm 2) (N x : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] sum (squareRows f) (pairSize N) (pairT N x) ≐
      sum (boxRows f) (boxSize N) (pairT N x) := by
  refine partial_reindex_sum _ _ forwardBody backwardBody _ _ _ (square_crossed N x hN) ?_ ?_
  · unfold rowSupport
    ipra_enter [hi, out] with [hN] using [TwistSquarePairIndex.subst_pairSize, TwistSquarePairBox.subst_boxSize]
    let i : PTm (n+1) := var 0
    let B := Syn.shift N
    let y := Syn.shift x
    have outside := le_congr (.eqRefl _) (forward_at B y i) out
    exact (recode_congr (outside_is_zero f B y i hN hi outside)).eqTrans recode_zero
  · unfold columnSupport
    ipra_enter [hj] using [TwistSquarePairIndex.subst_pairSize, TwistSquarePairBox.subst_boxSize]
    let j : PTm (n+1) := var 0
    let B := Syn.shift N
    let y := Syn.shift x
    refine .andI ?_ ?_
    · ipra_enter [inside]
      have selected := box_kept f B y j (lt_congr (backward_at B y j) (.eqRefl _) inside)
      exact recode_congr ((congrInst2 (squareRows f) (backward_at B y j) (.eqRefl _)).eqTrans selected.eqSymm)
    · ipra_enter [outside]
      have empty := box_empty f B y j (le_congr (.eqRefl _) (backward_at B y j) outside)
      exact (recode_congr empty).eqTrans recode_zero

#print axioms square_reindex_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarePairReindex
