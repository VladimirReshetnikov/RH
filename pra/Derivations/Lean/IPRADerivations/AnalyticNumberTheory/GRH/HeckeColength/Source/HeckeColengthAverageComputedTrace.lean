import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitRankSearch
import IPRADerivations.Foundations.RuntimePermutationFactorialBound

/-! Select and evaluate the original one-copy trace in the scalar
prime-power residue ring. The destination precision is independent of the
rank and of the valuation of the selected generator determinant. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageComputedTrace

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count count_zero parity_zero)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_fold_zero)
open HeckeColengthResidueDeterminant
  (residueDeterminant residue_determinant_single_at productTerm factorBody factorData)
open HeckeColengthSelectedDeterminant (residue_word_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial subst_factorial)
open HeckeColengthAverageOrbitMinorSearch (orbitMinorSearch orbitMinorRows orbitMinorColumns
  orbitMinorSearchBound orbitMinorCandidateDet)
open HeckeColengthAverageOrbitRankSearch (orbitRank orbit_rank_of_nonzero_candidate orbit_rank_selected_nonzero)
open HeckeColengthAverageTraceNumerator (zeroTraceAction orbit_trace_numerator_zero_of_action)
open HeckeColengthAverageDualMatrix (monomialDualMatrix)
open HeckeColengthAverageMomentWeight (momentProfile)
open HeckeColengthAverageOrbitGenerators (orbitGeneratorMatrix)
open HeckeColengthExponentWords (exponentCount)
open HeckeColengthResidueMatrixProduct (residueMatrixProductDims)
open HeckeColengthDiagonalWeights (inverseResidue)
open HeckeColengthPaidScalarQuotient (paidScalarQuotient)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthAverageSelectedTrace (packOrbitGenerators selectOrbitMinor selectedAverageTraceDenominator selectedAverageTraceNumerator
  selectedAverageTraceQuotient selected_average_trace_quotient_reads)
open HeckeColengthPackedMinor (residuePacket subst_residuePacket modulus width unitWord)

set_option autoImplicit false
set_option maxHeartbeats 430000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Pay the largest possible incidence determinant valuation above the
requested destination precision. -/
def orbitTraceWorkingPrecision (K d c : PTm k) : PTm k := c + succ (factorial (pw K d))
ipra_subst orbitTraceWorkingPrecision [PTm.subst_add, ConciseIPRA.PTm.subst_succ, subst_factorial, pw, subst_ap2]

/-- All monomial orbit data and weights are scalar. Use the rank-one
basis with unit coordinate one at the single working precision. -/
def orbitTraceScalarPacket (p K d c : PTm k) : PTm k :=
  residuePacket (pw p (orbitTraceWorkingPrecision K d c)) one zero zero one
ipra_subst orbitTraceScalarPacket [subst_residuePacket, pw, subst_ap2, subst_orbitTraceWorkingPrecision,
  ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem orbit_trace_scalar_packet_fields (p K d c : PTm k) :
    let R := orbitTraceScalarPacket p K d c
    Γ ⊢[PRAAx] (modulus R ≐ pw p (orbitTraceWorkingPrecision K d c)) ⋏ (width R ≐ one) ⋏ (unitWord R ≐ one) := by
  intro R
  let q := pw p (orbitTraceWorkingPrecision K d c)
  have head := fst_pair (Γ := Γ) (pairT q one) (pairT zero (pairT zero one))
  have tail := snd_pair (Γ := Γ) (pairT q one) (pairT zero (pairT zero one))
  exact .andI head.fstE (.andI head.sndE tail.sndE.sndE)

/-- The literal working modulus exceeds one at every prime. -/
theorem orbit_trace_scalar_modulus_nontrivial (p K d c : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt one (modulus (orbitTraceScalarPacket p K d c)) := by
  let f := factorial (pw K d)
  have exp : Γ ⊢[PRAAx] le one (orbitTraceWorkingPrecision K d c) :=
    le_trans (Common.one_le_succ f) (le_add_left (succ f) c)
  have primeBound : Γ ⊢[PRAAx] le two p := by
    unfold prime at hp
    exact hp.andE₁
  exact lt_congr (.eqRefl one) (orbit_trace_scalar_packet_fields p K d c).andE₁.eqSymm
    (le_trans primeBound (le_base_pw exp))

/-- The search-chosen actual rows and columns are used directly in the
one-copy trace quotient at the destination precision. -/
def computedAverageMonomialTrace (p K d a r t f m c : PTm k) : PTm k :=
  let h := orbitTraceWorkingPrecision K d c
  let R := orbitTraceScalarPacket p K d c
  let n := orbitRank R one K d a r t (pw K d)
  let w := orbitMinorSearch R one K d a r t n
  let rows := orbitMinorRows K d n w
  let cols := orbitMinorColumns K d n w
  selectedAverageTraceQuotient R one K d a r t p h f m rows cols n zero c

/-- A source witness of any bounded size certifies a live, nonzero
selected minor for the computed trace, at least as large as that witness. -/
theorem computed_average_trace_selection (p K d a r t c n w : PTm k)
    (hSize : Γ ⊢[PRAAx] le n (pw K d))
    (hWord : Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n)) :
    let R := orbitTraceScalarPacket p K d c
    let m := orbitRank R one K d a r t (pw K d)
    let s := orbitMinorSearch R one K d a r t m
    (Γ ⊢[PRAAx] neg (orbitMinorCandidateDet R one K d a r t n w ≐ zero)) →
    (Γ ⊢[PRAAx] (le n m) ⋏ (lt s (orbitMinorSearchBound K d m)) ⋏
      (neg (orbitMinorCandidateDet R one K d a r t m s ≐ zero))) := by
  intro R m s witness
  have reach := orbit_rank_of_nonzero_candidate R one K d a r t (pw K d) n w hSize hWord witness
  exact .andI reach.andE₂ (orbit_rank_selected_nonzero R one K d a r t (pw K d) reach.andE₁)

private theorem orbit_trace_empty_minor (p K d a r t c : PTm k)
    (hq : Γ ⊢[PRAAx] lt one (modulus (orbitTraceScalarPacket p K d c))) :
    let R := orbitTraceScalarPacket p K d c
    Γ ⊢[PRAAx] orbitMinorCandidateDet R one K d a r t zero zero ≐ one := by
  intro R
  let q := modulus R
  let D := width R
  let T := productTable R one
  let U := unitVector R
  let s := pw K d
  let u := s * exponentCount (momentProfile K d)
  let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) s u
  let A := selectOrbitMinor G (orbitMinorRows K d zero zero) (orbitMinorColumns K d zero zero) zero
  have fields := orbit_trace_scalar_packet_fields (Γ := Γ) p K d c
  have live : Γ ⊢[PRAAx] lt zero D :=
    lt_congr (.eqRefl _) fields.andE₂.andE₁.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have first : Γ ⊢[PRAAx] lt zero (count zero) :=
    lt_congr (.eqRefl _) count_zero.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have red := rem_of_lt (Common.pos_of_one_le (le_of_lt hq)) hq
  have det := residue_determinant_single_at q T D U A zero zero zero first live (parity_zero _) (by
    refine .allI (.impI (.impI ?_))
    let j : PTm (k+1) := var 0
    let Δ := neg (j ≐ Syn.shift (zero : PTm k)) :: lt j (Syn.shift (count (zero : PTm k))) :: Γ.map Fm.shift
    have countRead : Δ ⊢[PRAAx] Syn.shift (count (zero : PTm k)) ≐ one := by
      simpa only [Syn.shift, subst_count, ConciseIPRA.PTm.subst_zero] using (count_zero (Γ := Δ))
    have below : Δ ⊢[PRAAx] lt j one := lt_congr (.eqRefl _) countRead Prf.hyp1
    have indexZero : Δ ⊢[PRAAx] j ≐ Syn.shift (zero : PTm k) := by
      simpa only [Syn.shift, ConciseIPRA.PTm.subst_zero] using
        (le_antisymm (Order.le_of_lt_succ below) (zero_le j))
    exact .botE _ (Prf.hyp0.impE indexZero))
  have empty : Γ ⊢[PRAAx] productTerm q T D U A zero zero ≐ U :=
    product_fold_zero factorBody q T D U (factorData A zero (wordCode zero zero))
  have unit : Γ ⊢[PRAAx] entry U zero ≐ one := by
    have digit := residue_word_vector_at q D (unitWord R) zero live
    exact digit.eqTrans (by
      change Γ ⊢[PRAAx] rem (quo (unitWord R) (pw q zero)) q ≐ one
      have quoUnit : Γ ⊢[PRAAx] quo one one ≐ one :=
        Division.quo_eq_mul (.eqRefl one) (one_mul one).eqSymm
      have quotient := (congrAp2 quoF fields.andE₂.andE₂ (pw_zero q)).eqTrans quoUnit
      exact (congrAp2 remF quotient (.eqRefl q)).eqTrans red)
  exact det.eqTrans ((congrAp2 remF ((entry_congr empty (.eqRefl zero)).eqTrans unit)
    (.eqRefl q)).eqTrans red)

/-- The empty minor is a literal candidate even when every positive
dimension fails. The actual trace therefore always selects a nonzero
denominator when its working modulus exceeds one. -/
theorem computed_average_trace_denominator_nonzero (p K d a r t c : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) :
    let R := orbitTraceScalarPacket p K d c
    let n := orbitRank R one K d a r t (pw K d)
    let w := orbitMinorSearch R one K d a r t n
    Γ ⊢[PRAAx] (lt w (orbitMinorSearchBound K d n)) ⋏
      neg (orbitMinorCandidateDet R one K d a r t n w ≐ zero) := by
  intro R n w
  let s := pw K d
  let u := s * exponentCount (momentProfile K d)
  have size : Γ ⊢[PRAAx] orbitMinorSearchBound K d zero ≐ one :=
    (congrMul (pw_zero s) (pw_zero u)).eqTrans (one_mul one)
  have live : Γ ⊢[PRAAx] lt zero (orbitMinorSearchBound K d zero) :=
    lt_congr (.eqRefl _) size.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have qNontrivial := orbit_trace_scalar_modulus_nontrivial p K d c hp
  have empty := orbit_trace_empty_minor p K d a r t c qNontrivial
  have nonzero : Γ ⊢[PRAAx] neg (orbitMinorCandidateDet R one K d a r t zero zero ≐ zero) :=
    .impI (succ_ne_zero (empty.wk.eqSymm.eqTrans Prf.hyp0))
  have selected := computed_average_trace_selection p K d a r t c zero zero (zero_le s) live nonzero
  exact selected.andE₂

/-- Recover the original trace when the generated determinant numerator
pays its computed denominator at the required prime precision. -/
theorem computed_average_trace_reads (p K d a r t f m c X : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) :
    let h := orbitTraceWorkingPrecision K d c
    let R := orbitTraceScalarPacket p K d c
    let n := orbitRank R one K d a r t (pw K d)
    let w := orbitMinorSearch R one K d a r t n
    let rows := orbitMinorRows K d n w
    let cols := orbitMinorColumns K d n w
    let D := selectedAverageTraceDenominator R one K d a r t rows cols n
    let Y := selectedAverageTraceNumerator R one K d a r t p h f m rows cols n zero
    let q := pw p (val p D) * pw p c
    (Γ ⊢[PRAAx] neg (D ≐ zero)) → (Γ ⊢[PRAAx] rem (D*X) q ≐ rem Y q) →
    (Γ ⊢[PRAAx] computedAverageMonomialTrace p K d a r t f m c ≐ rem X (pw p c)) := by
  intro h R n w rows cols D Y q hd pay
  have positive : Γ ⊢[PRAAx] D ≐ succ (pred D) := by
    refine .orE (zero_or_succ D) ?_ Prf.hyp0
    exact .botE _ (hd.wk.impE Prf.hyp0)
  exact selected_average_trace_quotient_reads R one K d a r t p h f m rows cols n zero c X hp positive pay

/-- The numerator payment suffices for trace recovery. The bounded
search supplies its own nonzero denominator at every prime. -/
theorem computed_average_trace_reads_of_payment (p K d a r t f m c X : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) :
    let h := orbitTraceWorkingPrecision K d c
    let R := orbitTraceScalarPacket p K d c
    let n := orbitRank R one K d a r t (pw K d)
    let w := orbitMinorSearch R one K d a r t n
    let rows := orbitMinorRows K d n w
    let cols := orbitMinorColumns K d n w
    let D := selectedAverageTraceDenominator R one K d a r t rows cols n
    let Y := selectedAverageTraceNumerator R one K d a r t p h f m rows cols n zero
    let q := pw p (val p D) * pw p c
    (Γ ⊢[PRAAx] rem (D*X) q ≐ rem Y q) →
    (Γ ⊢[PRAAx] computedAverageMonomialTrace p K d a r t f m c ≐ rem X (pw p c)) := by
  intro h R n w rows cols D Y q pay
  exact computed_average_trace_reads p K d a r t f m c X hp
    (computed_average_trace_denominator_nonzero p K d a r t c hp).andE₂ pay

/-- If the actual restricted action vanishes at the working precision,
the actual computed trace vanishes at the destination precision. This
uses the same selected orbit columns and scalar quotient throughout. -/
theorem computed_average_trace_zero_of_selected_action (p K d a r t f m c : PTm k) :
    let h := orbitTraceWorkingPrecision K d c
    let R := orbitTraceScalarPacket p K d c
    let s := pw K d
    let u := s*exponentCount (momentProfile K d)
    let n := orbitRank R one K d a r t s
    let w := orbitMinorSearch R one K d a r t n
    let rows := orbitMinorRows K d n w
    let cols := orbitMinorColumns K d n w
    let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) s u
    let E := monomialDualMatrix R K d r p h f m
    let C := selectOrbitMinor (residueMatrixProductDims R one E G s s u) rows cols n
    (Γ ⊢[PRAAx] zeroTraceAction C n (width R)) →
    (Γ ⊢[PRAAx] computedAverageMonomialTrace p K d a r t f m c ≐ zero) := by
  intro h R s u n w rows cols G E C vanish
  let A := selectOrbitMinor G rows cols n
  let Y := selectedAverageTraceNumerator R one K d a r t p h f m rows cols n zero
  let D := selectedAverageTraceDenominator R one K d a r t rows cols n
  let v := pw p (val p D)
  let q := pw p c
  let inv := inverseResidue (quo D v) q
  have dim : Γ ⊢[PRAAx] width R ≐ one := (orbit_trace_scalar_packet_fields p K d c).andE₂.andE₁
  have live : Γ ⊢[PRAAx] lt zero (width R) := lt_congr (.eqRefl _) dim.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have zeroNumerator : Γ ⊢[PRAAx] Y ≐ zero := orbit_trace_numerator_zero_of_action (modulus R) (productTable R one)
    (width R) (unitVector R) A C n zero live vanish
  have divide := (congrAp2 quoF zeroNumerator (.eqRefl v)).eqTrans (quo_zero v)
  change Γ ⊢[PRAAx] rem (quo Y v * inv) q ≐ zero
  exact (congrAp2 remF ((congrMul divide (.eqRefl inv)).eqTrans (zero_mul inv)) (.eqRefl q)).eqTrans (rem_zero q)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageComputedTrace
