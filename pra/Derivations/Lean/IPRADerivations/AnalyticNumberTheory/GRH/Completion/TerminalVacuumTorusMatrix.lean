import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTorusAverage

/-! Exchange the two literal torsion sums in the order of the source
Fourier inversion. Each phase is the product on one actual radix word. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum sum_congr_bounded termsEqual multiplyBody sum_multiply)
open GaussianRationalFubini
  (row rowBody row_sum_at rowFirst columnFirst)
open GaussianRationalHorner (qmul)
open GaussianRationalTupleExpansion (choiceProduct tupleBody tupleData tupleSum)
open TerminalVacuumTorusAverage (data term term_at observation)
open TerminalVacuumTorusCycles (tensorBody cycle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrixTerm (f u : PTm 2) (p P D j r x : PTm n) :=
  qmul (inst2 u j x) (choiceProduct tensorBody P D r (TerminalVacuumTorusCycles.data p P (inst2 f j x)))

ipra_subst matrixTerm [subst_inst2,GaussianRationalTupleExpansion.subst_choiceProduct,
  TerminalVacuumTorusCycles.subst_data]

def matrix (f u : PTm 2) : PTm 3 :=
  matrixTerm f u (fstT (fstT (var 2))) (sndT (fstT (var 2))) (fstT (sndT (var 2))) (var 0) (var 1)
    (sndT (sndT (var 2)))

theorem matrix_at (f u : PTm 2) (p P D j r x : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrix f u) j r (data p P D x) ≐ matrixTerm f u p P D j r x := by
  simp only [matrix,inst3,subst_matrixTerm,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  unfold data
  have a := fst_pair (Γ := Γ) (pairT p P) (pairT D x)
  have b := snd_pair (Γ := Γ) (pairT p P) (pairT D x)
  ipra_congr (matrixTerm f u (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrFst a).eqTrans (fst_pair _ _),(congrSnd a).eqTrans (snd_pair _ _),
      (congrFst b).eqTrans (fst_pair _ _),.eqRefl j,.eqRefl r,(congrSnd b).eqTrans (snd_pair _ _)]
    using [subst_matrixTerm]

private theorem row_read (f u : PTm 2) (p P D j x : PTm n) :
    Γ ⊢[PRAAx] row (matrix f u) j (pw P D) (data p P D x) ≐ term f u p P D j x := by
  let y := TerminalVacuumTorusCycles.data p P (inst2 f j x)
  let w := inst2 u j x
  unfold row term TerminalVacuumTorusAverage.inner cycle tupleSum
  refine (GaussianRationalFiniteSum.sum_congr_bounded (rowBody (matrix f u)) (multiplyBody (tupleBody tensorBody))
    (pw P D) (pairT j (data p P D x)) (pairT w (tupleData P D y)) ?_).eqTrans
    ((sum_multiply (tupleBody tensorBody) w (pw P D) (tupleData P D y)).eqTrans
      (GaussianRationalPowerAlgebra.qmul_commutative _ _))
  unfold termsEqual
  ipra_enter [_index] using [TerminalVacuumTorusAverage.subst_data,GaussianRationalTupleExpansion.subst_tupleData,
    TerminalVacuumTorusCycles.subst_data,w,y]
  let S (a : PTm n) := Syn.shift a
  let y' := TerminalVacuumTorusCycles.data (S p) (S P) (inst2 f (S j) (S x))
  let v := inst2 u (S j) (S x)
  let r : PTm (n+1) := var 0
  let Δ := lt r (pw (S P) (S D)) :: Γ.map Fm.shift
  let z := data (S p) (S P) (S D) (S x)
  have left := (congrInst3 (Γ := Δ) (matrix f u) (fst_pair (S j) z) (.eqRefl r) (snd_pair (S j) z)).eqTrans
    (matrix_at f u (S p) (S P) (S D) (S j) r (S x))
  have right := (GaussianRationalFiniteSum.multiply_body_at (Γ := Δ) (tupleBody tensorBody) v r (tupleData (S P) (S D) y')).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl v)
      (GaussianRationalTupleExpansion.tuple_body_at tensorBody (S P) (S D) y' r))
  exact left.eqTrans right.eqSymm

/-- The original position-first finite double sum is exactly the
frequency-first observation. -/
theorem exchange (f u : PTm 2) (p P D N x : PTm n) :
    Γ ⊢[PRAAx] columnFirst (matrix f u) (succ N) (pw P D) (data p P D x) ≐ observation f u p P D N x := by
  refine (GaussianRationalFubini.fubini (matrix f u) (succ N) (pw P D) (data p P D x)).eqSymm.eqTrans ?_
  unfold rowFirst observation
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold termsEqual
  ipra_enter [_index] using [TerminalVacuumTorusAverage.subst_data]
  let S (a : PTm n) := Syn.shift a
  let j : PTm (n+1) := var 0
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact (row_sum_at (matrix f u) j (pw (S P) (S D)) (data (S p) (S P) (S D) (S x))).eqTrans
    ((row_read f u (S p) (S P) (S D) j (S x)).eqTrans (term_at f u (S p) (S P) (S D) j (S x)).eqSymm)

#print axioms exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusMatrix
