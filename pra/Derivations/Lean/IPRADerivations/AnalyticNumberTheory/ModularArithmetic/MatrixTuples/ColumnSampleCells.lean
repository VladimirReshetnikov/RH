import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnChartCells
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnChartError
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaskedFiber
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaskedError

/-! # Computing chart mass from the scaled distribution

The chart indicator first tests integrality and then reads a bit
at the deep matrix code. The second test is constant on each
fiber of that code. Move it outside the fiber sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open PackedRectangle (chartIndicator chartIndicator_at chartBit_cases chartInput chartInput_at
  chartPointArgs subst_chartPointArgs pieceLimit subst_pieceLimit pieceModulus subst_pieceModulus
  size subst_size sampleCode sampleWeight sampleCode_at sampleWeight_at sampleCode_covers
  sampleArgs subst_sampleArgs pieceIntegralBit)
open GaussianRationalFubini (columnBody column_entry)
open RationalAlgebra (multiply_congr)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalIncidence (entries weighted_entry)
open RationalMatrixAlgebra (condVal subst_condVal condVal_congr maskedFiber_sum maskedFiberInputs
  maskedFiberBits maskedFiberRows natCode_band_weight)
open RationalSignedInteger (natCode_congr)
open RationalWeightedFubini (weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

theorem chartMass_term (F G B K W : PTm 2) (p a m L x y w X v i : PTm n) :
    let b := pieceLimit p a m
    let r := rem v b
    let data := sampleArgs p a m (fstT r) y w
    let params := chartArgs p a m L x y w X (quo v b) r
    let A := weighted (entries (chartIndicator F G B) (chartInput K)) W
    Γ ⊢[PRAAx] inst2 (columnBody A) i (pairT v (pairT (chartPointArgs p a m L x y X) w)) ≐
      condVal (inst2 (chartTest F G B) (inst2 (sampleCode K) i data) params)
        (inst2 (sampleWeight K W) i data) scalarZero := by
  intro b r data params A
  have code := sampleCode_at (Γ := Γ) K p a m (fstT r) y w i
  have test := (congrInst2 (chartTest F G B) code (.eqRefl params)).eqTrans
    (chartTest_at F G B p a m L x y w X (quo v b) r _)
  have input := chartInput_at (Γ := Γ) K p a m L x y X i
  have count := (congrInst2 (chartIndicator F G B) (.eqRefl v) input).eqTrans
    (chartIndicator_at F G B p a m L x (inst2 K i y) X v)
  exact ipra_chain [column_entry A i v _,
    weighted_entry (chartIndicator F G B) (chartInput K) W i v _ w,
    multiply_congr (natCode_congr count) (.eqRefl _),
    natCode_band_weight (pieceIntegralBit p a m (fstT r) (inst2 K i y)) (inst2 W i w)
      (chartBit_cases F G B p a m L x X (quo v b) r _),
    ← condVal_congr test (sampleWeight_at K W p a m (fstT r) y w i) (.eqRefl _)]

theorem chartMass_cells (F G B K W : PTm 2) (a m L x N y w X v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    let b := pieceLimit p a m
    Γ ⊢[PRAAx] chartMass F G B K W p a m L x N y w X v ≐
      sum (cellTerms F G B K W) (size (pieceModulus p a) m m)
        (pairT N (chartArgs p a m L x y w X (quo v b) (rem v b))) := by
  intro b
  refine maskedFiber_sum (W := sampleWeight K W) (test := chartTest F G B)
    (t := chartArgs p a m L x y w X (quo v b) (rem v b))
    (sampleCode_covers K a m (fstT (rem v b)) N y w hp) ?_ ?_ ?_
  · dsimp only [b]
    unfold maskedFiberInputs
    ipra_enter [_hi] using [subst_inst2,subst_pairT,subst_condVal,subst_scalarZero,
      subst_chartPointArgs,subst_sampleArgs,subst_chartArgs,subst_fstT,subst_pieceLimit,subst_ap2]
    rw [← GaussianRationalFubini.column_body_at]
    exact chartMass_term F G B K W _ _ _ _ _ _ _ _ _ _
  · dsimp only [b]
    unfold maskedFiberBits Bit
    ipra_enter [_hj] using [subst_inst2,subst_chartArgs,subst_ap2,subst_size,subst_pieceModulus]
    ipra_rw [chartTest_at]
    exact chartBit_cases _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only [b]
  unfold maskedFiberRows
  ipra_enter [_hj] using [subst_inst2,subst_pairT,subst_condVal,subst_scalarZero,
    subst_sampleArgs,subst_chartArgs,subst_ap2,subst_fstT,subst_size,subst_pieceModulus]
  exact (cellTerms_at F G B K W _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (condVal_congr (chartTest_at F G B _ _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _))

#print axioms chartMass_term
#print axioms chartMass_cells

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
