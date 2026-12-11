import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPairExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquarePairIndex
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums

/-! Group the exact finite theta second moment by input pair, using the
same quotient/remainder enumeration as the square-factor decoder. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFamilyReindex

open_ipra
open LeanProofs.IPRA.Analysis
open TwistThetaPairExpansion (thetaBody pairBody rowData subst_rowData expand_at)
open TwistSquarePairIndex (pairSize)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr)
open GaussianRationalFubini (row rowFirst columnFirst)
open GaussianRationalBlockSums (blockTotal sum_blocks block_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def flatBody (f : PTm 2) : PTm 2 :=
  inst3 (pairBody f) (quo (var 0) (fstT (var 1))) (rem (var 0) (fstT (var 1))) (sndT (var 1))

private theorem flat_at (f : PTm 2) (N i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (flatBody f) i (pairT N x) ≐ inst3 (pairBody f) (quo i N) (rem i N) x := by
  simp only [flatBody, inst2, subst_inst3, subst_ap2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst3 (pairBody f) (congrAp2 quoF (.eqRefl _) (fst_pair _ _))
    (congrAp2 remF (.eqRefl _) (fst_pair _ _)) (snd_pair _ _)

private theorem flatten (f : PTm 2) (N x : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] sum (flatBody f) (pairSize N) (pairT N x) ≐ rowFirst (pairBody f) N N x := by
  refine (sum_blocks (flatBody f) N N (pairT N x)).eqTrans ?_
  unfold blockTotal
  ipra_qsum_congr with [hN] using [subst_pairT]
  let M := Syn.shift N
  let y := Syn.shift x
  let a : PTm (n+1) := var 0
  refine (block_body_at (flatBody f) M a (pairT M y)).eqTrans ?_
  ipra_qsum_congr [hb] with [hN] using [subst_pairT]
  let B := Syn.shift M
  let z := Syn.shift y
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let index := B*i+j
  have read := div_mod_unique_at (Common.pos_of_one_le hN) (.eqRefl index) hb
  exact (flat_at f B index z).eqTrans (congrInst3 (pairBody f) read.andE₁ read.andE₂ (.eqRefl _))

def familyData (N X x : PTm n) : PTm n := pairT N (pairT X x)

ipra_subst familyData

def grid (f : PTm 2) : PTm 3 :=
  inst2 (flatBody f) (var 1) (pairT (fstT (var 2))
    (rowData (fstT (sndT (var 2))) (var 0) (sndT (sndT (var 2)))))

theorem grid_at (f : PTm 2) (N X i j x : PTm n) :
    Γ ⊢[PRAAx] inst3 (grid f) i j (familyData N X x) ≐
      inst3 (pairBody f) (quo j N) (rem j N) (rowData X i x) := by
  simp only [grid, inst3, subst_inst2, subst_pairT, subst_rowData, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, familyData]
  refine (congrInst2 (flatBody f) (.eqRefl _) ?_).eqTrans (flat_at f N j (rowData X i x))
  ipra_rw [fst_pair, snd_pair, fst_pair, snd_pair]

private def momentBody (f : PTm 2) : PTm 2 :=
  let d := var 1
  let theta := sum (thetaBody f) (fstT d) (rowData (fstT (sndT d)) (var 0) (sndT (sndT d)))
  qmul theta (point theta)

def moment (f : PTm 2) (N X x : PTm n) : PTm n := sum (momentBody f) X (familyData N X x)

private theorem moment_body_at (f : PTm 2) (N X i x : PTm n) :
    let theta := sum (thetaBody f) N (rowData X i x)
    Γ ⊢[PRAAx] inst2 (momentBody f) i (familyData N X x) ≐ qmul theta (point theta) := by
  simp only [momentBody, inst2, subst_qmul, subst_point, subst_sum, subst_rowData, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, familyData]
  ipra_rw [fst_pair, snd_pair, fst_pair, snd_pair]

/-- The exact whole family moment with the input pair as the outer index. -/
theorem by_pair (f : PTm 2) (N X x : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] moment f N X x ≐ columnFirst (grid f) X (pairSize N) (familyData N X x) := by
  unfold moment
  ipra_qsum_fubini ←
  ipra_qsum_congr [hi] with [hN] using [subst_familyData]
  let M := Syn.shift N
  let Y := Syn.shift X
  let y := Syn.shift x
  let i : PTm (n+1) := var 0
  refine (moment_body_at f M Y i y).eqTrans ((expand_at f M Y i y hi).eqTrans
    ((flatten f M (rowData Y i y) hN).eqSymm.eqTrans ?_))
  ipra_qsum_congr using [subst_familyData, subst_rowData]
  let B := Syn.shift M
  let Z := Syn.shift Y
  let z := Syn.shift y
  let j : PTm (n+2) := var 0
  exact (flat_at f B j (rowData Z (var 1) z)).eqTrans (grid_at f B Z (var 1) j z).eqSymm

#print axioms by_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFamilyReindex
