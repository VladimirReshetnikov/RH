import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageDualTraceContraction
import IPRADerivations.Foundations.CrtCoprime
import IPRADerivations.Combinatorics.LegendreFact
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminantBalance

/-! Lower the working-modulus comparison to the precision consumed by
the actual quotient. A bounded signed determinant balance supplies the
valuation bound through the literal remainder arithmetic. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageTraceHeadroom

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.BoundedSyntax (bit_cases)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (power_positive divide_spec)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open LeanProofs.IPRA.Foundations.CrtCoprime (rem_down)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial factorial_succ subst_factorial count_factorial_bound)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val val_dvd pw_pos' lt_pw)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_trans')
open HeckeColengthAverageComputedTrace (orbitTraceWorkingPrecision orbitTraceScalarPacket subst_orbitTraceScalarPacket
  orbit_trace_scalar_packet_fields orbit_trace_scalar_modulus_nontrivial computedAverageMonomialTrace computed_average_trace_reads_of_payment
  computed_average_trace_denominator_nonzero)
open HeckeColengthAverageDualMatrix (monomialDualMatrix)
open HeckeColengthAverageDualTraceContraction (scalarMonomialTrace computed_average_trace_numerator_diagonal)
open HeckeColengthAverageMomentWeight (momentProfile subst_momentProfile)
open HeckeColengthAverageOrbitBorder (orbitMinorTable subst_orbitMinorTable)
open HeckeColengthAverageOrbitGenerators (orbitGeneratorMatrix subst_orbitGeneratorMatrix orbit_generator_matrix_at largeTensorWeightBit)
open HeckeColengthAverageOrbitIncidence (orbitRowMultiplicity orbitIncidenceBit)
open HeckeColengthAverageOrbitWords (orbitWordIncidence)
open HeckeColengthAverageOrbitMinorSearch (orbitMinorRows orbitMinorColumns orbitMinorCandidateDet orbitMinorSearch)
open HeckeColengthAverageOrbitRankSearch (orbitRank orbitRankOffset)
open HeckeColengthAverageSelectedTrace (selectedAverageTraceNumerator packOrbitGenerators subst_packOrbitGenerators
  select_orbit_minor_at pack_orbit_generators_at)
open HeckeColengthExponentWords (exponentWords exponentCount subst_exponentCount)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueDeterminant (residue_determinant_coordinate_reduced)
open HeckeColengthResidueDeterminantBalance (scalarUnitEntries residueDeterminantPart residue_determinant_signed_balance
  scalar_residue_determinant_parts_count_bound)
open HeckeColengthResidueSums (scalar_vector_at)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A nonzero reduced residue with a bounded signed representative has
valuation at most that bound, in the original object language. -/
theorem valuation_of_short_signed_residue (p c B X Y D : PTm k)
    (hp : Γ ⊢[PRAAx] le two p)
    (hX : Γ ⊢[PRAAx] le X B) (hY : Γ ⊢[PRAAx] le Y B)
    (hn : Γ ⊢[PRAAx] neg (D ≐ zero)) :
    let Q := pw p (c + succ B)
    (Γ ⊢[PRAAx] lt D Q) →
    (Γ ⊢[PRAAx] rem (D + Y) Q ≐ rem X Q) →
    (Γ ⊢[PRAAx] le (val p D) B) := by
  intro Q hRed balance
  let q := pw p (succ B)
  have pPos := Common.pos_of_one_le (le_trans le_one_two hp)
  have qPos := pw_pos' pPos (succ B)
  have QPos := pw_pos' pPos (c + succ B)
  have qDvd : Γ ⊢[PRAAx] dvd q Q := pw_dvd_pw pPos (le_add_left (succ B) c)
  have big : Γ ⊢[PRAAx] lt B q := lt_of_le_of_lt (le_succ_self B) (lt_pw hp (succ B))
  refine .orE (lt_or_le B (val p D)) ?_ Prf.hyp0
  let Δ := lt B (val p D) :: Γ
  have qDvdD : Δ ⊢[PRAAx] dvd q D :=
    dvd_trans' qPos.wk (pw_pos' pPos.wk (val p D)) (pw_dvd_pw pPos.wk Prf.hyp0) val_dvd
  have down := rem_down (Γ := Δ) qPos.wk QPos.wk qDvd.wk balance.wk
  have low := rem_add_congr qPos.wk (qDvdD.eqTrans (rem_zero q).eqSymm) (.eqRefl (rem Y q))
  have reduced : Δ ⊢[PRAAx] rem (D + Y) q ≐ Y :=
    low.eqTrans ((congrAp2 remF (zero_add Y) (.eqRefl q)).eqTrans
      (rem_of_lt qPos.wk (lt_of_le_of_lt hY.wk big.wk)))
  have eq : Δ ⊢[PRAAx] X ≐ Y :=
    (rem_of_lt qPos.wk (lt_of_le_of_lt hX.wk big.wk)).eqSymm.eqTrans (down.eqSymm.eqTrans reduced)
  have zero : Δ ⊢[PRAAx] rem D Q ≐ rem zero Q :=
    rem_of_balanced_add QPos.wk (.eqRefl (D + Y)) (zero_add Y) (.eqRefl (rem Y Q))
      (balance.wk.eqTrans (congrAp2 remF eq (.eqRefl Q)))
  exact .botE _ (hn.wk.impE ((rem_of_lt QPos.wk hRed.wk).eqSymm.eqTrans (zero.eqTrans (rem_zero Q))))

/-- A congruence at the working prime-power precision pays the original
quotient whenever the working exponent covers the valuation and requested
destination digits. -/
theorem working_trace_payment_at_quotient (p h c D Y X : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (cover : Γ ⊢[PRAAx] le (val p D + c) h)
    (payment : Γ ⊢[PRAAx] Y ≐ rem (D * X) (pw p h)) :
    let q := pw p (val p D) * pw p c
    Γ ⊢[PRAAx] rem (D * X) q ≐ rem Y q := by
  intro q
  let Q := pw p h
  let e := val p D + c
  have pPos := prime_eq_succ_pred hp
  have smallPos := pw_pos' pPos e
  have largePos := pw_pos' pPos h
  have dvd : Γ ⊢[PRAAx] dvd (pw p e) Q := pw_dvd_pw pPos cover
  have working : Γ ⊢[PRAAx] rem Y Q ≐ rem (D * X) Q := rem_eq_of_eq_rem largePos payment
  have down := rem_down smallPos largePos dvd working.eqSymm
  have low := pw_add (Γ := Γ) p (val p D) c
  exact (congrAp2 remF (.eqRefl (D * X)) low.eqSymm).eqTrans
    (down.eqTrans (congrAp2 remF (.eqRefl Y) low))

/-- It suffices to bound the two signed counts and establish their
modular balance for the actual search-selected determinant. The search
gives nonzero and the literal determinant gives its own reduction bound. -/
theorem computed_average_trace_signed_headroom (p K d a r t c X Y : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) :
    let s := pw K d
    let B := factorial s
    let R := orbitTraceScalarPacket p K d c
    let n := orbitRank R one K d a r t s
    let w := orbitMinorSearch R one K d a r t n
    let D := orbitMinorCandidateDet R one K d a r t n w
    (Γ ⊢[PRAAx] le X B) → (Γ ⊢[PRAAx] le Y B) →
    (Γ ⊢[PRAAx] rem (D + Y) (modulus R) ≐ rem X (modulus R)) →
    (Γ ⊢[PRAAx] le (val p D + c) (orbitTraceWorkingPrecision K d c)) := by
  intro s B R n w D hX hY balance
  let q := modulus R
  let Q := pw p (orbitTraceWorkingPrecision K d c)
  let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) s
    (s * exponentCount (momentProfile K d))
  let A := orbitMinorTable G K d n w
  have fields := orbit_trace_scalar_packet_fields (Γ := Γ) p K d c
  have modEq : Γ ⊢[PRAAx] q ≐ Q := fields.andE₁
  have live : Γ ⊢[PRAAx] lt zero (width R) :=
    lt_congr (.eqRefl _) fields.andE₂.andE₁.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have q1 : Γ ⊢[PRAAx] le one q :=
    le_trans le_one_two (orbit_trace_scalar_modulus_nontrivial p K d c hp)
  have red : Γ ⊢[PRAAx] rem D q ≐ D :=
    residue_determinant_coordinate_reduced q (productTable R one) (width R) (unitVector R) A n zero q1 live
  have hRed : Γ ⊢[PRAAx] lt D Q := lt_congr red modEq (rem_lt D q q1)
  have hn : Γ ⊢[PRAAx] neg (D ≐ zero) := (computed_average_trace_denominator_nonzero p K d a r t c hp).andE₂
  have balanceQ := (congrAp2 remF (.eqRefl (D + Y)) modEq.eqSymm).eqTrans
    (balance.eqTrans (congrAp2 remF (.eqRefl X) modEq))
  have hp2 : Γ ⊢[PRAAx] le two p := hp.andE₁
  have cap := valuation_of_short_signed_residue p c B X Y D hp2 hX hY hn hRed balanceQ
  exact le_congr (.eqRefl _) (add_comm (succ B) c)
    (add_le_add_right c (le_trans cap (le_succ_self B)))

/-- At the requested precision the computed trace equals the ordinary
supported monomial trace when the actual determinant has enough digits
available in the working modulus. -/
theorem computed_average_trace_reads_diagonal_of_headroom (p K d a r t f m c : PTm k)
    (hp : Γ ⊢[PRAAx] prime p)
    (hK : Γ ⊢[PRAAx] le one K) (ha : Γ ⊢[PRAAx] lt a K) (hr : Γ ⊢[PRAAx] lt r K)
    (hm : Γ ⊢[PRAAx] lt m (exponentCount (momentProfile K d))) :
    let P := momentProfile K d
    let A := residueWordVector (succ (succ d)) (K * K) (entry (exponentWords P) m)
    let h := orbitTraceWorkingPrecision K d c
    let R := orbitTraceScalarPacket p K d c
    let s := pw K d
    let n := orbitRank R one K d a r t s
    let w := orbitMinorSearch R one K d a r t n
    let E := monomialDualMatrix R K d r p h f m
    let D := orbitMinorCandidateDet R one K d a r t n w
    (Γ ⊢[PRAAx] lt (t + orbitRowMultiplicity K A a) (orbitRowMultiplicity K A r)) →
    (Γ ⊢[PRAAx] le (val p D + c) h) →
    (Γ ⊢[PRAAx] computedAverageMonomialTrace p K d a r t f m c ≐ rem (scalarMonomialTrace E s) (pw p c)) := by
  intro P A h R s n w E D bad cover
  let X := scalarMonomialTrace E s
  let Y := selectedAverageTraceNumerator R one K d a r t p h f m
    (orbitMinorRows K d n w) (orbitMinorColumns K d n w) n zero
  have qEq : Γ ⊢[PRAAx] modulus R ≐ pw p h := (orbit_trace_scalar_packet_fields p K d c).andE₁
  have numerator := computed_average_trace_numerator_diagonal p K d a r t f m c hp hK ha hr hm bad
  have working : Γ ⊢[PRAAx] Y ≐ rem (D * X) (pw p h) :=
    numerator.eqTrans (congrAp2 remF (.eqRefl (D * X)) qEq)
  exact computed_average_trace_reads_of_payment p K d a r t f m c X hp
    (working_trace_payment_at_quotient p h c D Y X hp cover working)

private theorem scalar_unit_coordinate (R : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] lt zero (width R))
    (hu : Γ ⊢[PRAAx] unitWord R ≐ one) :
    Γ ⊢[PRAAx] entry (unitVector R) zero ≐ one := by
  let q := modulus R
  have digit := residue_word_vector_at q (width R) (unitWord R) zero hD
  have read : Γ ⊢[PRAAx] quo (unitWord R) (pw q zero) ≐ one :=
    (congrAp2 quoF hu (pw_zero q)).eqTrans (Division.quo_eq_mul (.eqRefl one) (one_mul one).eqSymm)
  exact digit.eqTrans ((congrAp2 remF read (.eqRefl q)).eqTrans
    (rem_of_lt (Common.pos_of_one_le (le_trans le_one_two hq)) hq))

private theorem packed_generator_scalar_bound (R K d a r t i j : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] lt zero (width R))
    (hu : Γ ⊢[PRAAx] unitWord R ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (pw K d)) (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d))) :
    let s := pw K d
    let u := s * exponentCount (momentProfile K d)
    let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) s u
    Γ ⊢[PRAAx] le (entry (cell G i j) zero) one := by
  intro s u G
  let q := modulus R
  let dR := width R
  let W := orbitGeneratorMatrix K d a r t
  let N := exponentCount (momentProfile K d)
  let J := quo j N
  let M := entry (exponentWords (momentProfile K d)) (rem j N)
  let B := orbitWordIncidence K d r i J M
  have large : Γ ⊢[PRAAx] le (largeTensorWeightBit K d a r t J) one := Common.eqb_le_one _ _
  have bCases : Γ ⊢[PRAAx] (B ≐ zero) ⋎ (B ≐ one) := by
    unfold B orbitWordIncidence orbitIncidenceBit
    exact LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases _ _
  have bBound : Γ ⊢[PRAAx] le B one := by
    refine .orE bCases ?_ ?_
    · exact le_congr (Prf.hyp0 : (B ≐ zero) :: Γ ⊢[PRAAx] B ≐ zero).eqSymm (.eqRefl one) (zero_le one)
    · exact le_congr (Prf.hyp0 : (B ≐ one) :: Γ ⊢[PRAAx] B ≐ one).eqSymm (.eqRefl one) (le_refl one)
  have integer : Γ ⊢[PRAAx] le (cell W i j) one :=
    le_congr (orbit_generator_matrix_at K d a r t i j hi hj).eqSymm (one_mul one)
      (Common.mul_le_mul large bBound)
  have unit := scalar_unit_coordinate R hq hD hu
  have read := (entry_congr (pack_orbit_generators_at R W s u i j hi hj) (.eqRefl zero)).eqTrans
    ((scalar_vector_at q dR (cell W i j) (unitVector R) zero hD).eqTrans
      (congrAp2 remF ((congrMul (.eqRefl _) unit).eqTrans (show Γ ⊢[PRAAx] cell W i j * one ≐ cell W i j by ipra_ring))
        (.eqRefl q)))
  have reduced := rem_of_lt (Common.pos_of_one_le (le_trans le_one_two hq)) (lt_of_le_of_lt integer hq)
  exact le_congr (read.eqTrans reduced).eqSymm (.eqRefl one) integer

private theorem selected_generator_scalar_bounds (p K d a r t c n w m : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hK : Γ ⊢[PRAAx] le one K)
    (hm : Γ ⊢[PRAAx] lt m (exponentCount (momentProfile K d))) :
    let R := orbitTraceScalarPacket p K d c
    let s := pw K d
    let u := s * exponentCount (momentProfile K d)
    let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) s u
    Γ ⊢[PRAAx] scalarUnitEntries (orbitMinorTable G K d n w) n := by
  intro R s u G
  refine .allI (.impI (.allI (.impI ?_)))
  let sh := fun (z : PTm k) => Syn.shift (Syn.shift z)
  let i : PTm (k+2) := Syn.shift (var 0 : PTm (k+1))
  let j : PTm (k+2) := var 0
  let Δ := lt j (sh n) :: (lt (var 0) (Syn.shift n) :: Γ.map Fm.shift).map Fm.shift
  let s' := pw (sh K) (sh d)
  let N' := exponentCount (momentProfile (sh K) (sh d))
  let u' := s' * N'
  let R' := orbitTraceScalarPacket (sh p) (sh K) (sh d) (sh c)
  let G' := packOrbitGenerators R' (orbitGeneratorMatrix (sh K) (sh d) (sh a) (sh r) (sh t)) s' u'
  let rows := orbitMinorRows (sh K) (sh d) (sh n) (sh w)
  let cols := orbitMinorColumns (sh K) (sh d) (sh n) (sh w)
  have hi : Δ ⊢[PRAAx] lt i (sh n) :=
    (Order.shift_lt (Prf.hyp0 : lt (var 0) (Syn.shift n) :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift n))).wk
  have hj : Δ ⊢[PRAAx] lt j (sh n) := Prf.hyp0
  have hp' : Δ ⊢[PRAAx] prime (sh p) := by
    simpa only [Δ, sh, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.wk.shift.wk
  have hK' : Δ ⊢[PRAAx] le one (sh K) := (Order.shift_one_le (Order.shift_one_le hK).wk).wk
  have hm' : Δ ⊢[PRAAx] lt (sh m) N' := by
    simpa only [Δ, sh, N', Syn.shift, subst_exponentCount, subst_momentProfile] using
      (Order.shift_lt (Order.shift_lt hm).wk).wk
  have hs' : Δ ⊢[PRAAx] le one s' := power_positive (sh K) (sh d) hK'
  have hu' : Δ ⊢[PRAAx] le one u' := Common.one_le_mul _ _ hs'
    (le_trans (Order.succ_le_succ (zero_le (sh m))) hm')
  let rLabel := rem (sh w) (pw s' (sh n))
  let cLabel := quo (sh w) (pw s' (sh n))
  have ri : Δ ⊢[PRAAx] lt (entry rows i) s' :=
    lt_congr (residue_word_vector_at s' (sh n) rLabel i hi).eqSymm (.eqRefl s')
      (divide_spec s' (quo rLabel (pw s' i)) hs').andE₂
  have cj : Δ ⊢[PRAAx] lt (entry cols j) u' :=
    lt_congr (residue_word_vector_at u' (sh n) cLabel j hj).eqSymm (.eqRefl u')
      (divide_spec u' (quo cLabel (pw u' j)) hu').andE₂
  have fields := orbit_trace_scalar_packet_fields (Γ := Δ) (sh p) (sh K) (sh d) (sh c)
  have live : Δ ⊢[PRAAx] lt zero (width R') :=
    lt_congr (.eqRefl _) fields.andE₂.andE₁.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have q2 : Δ ⊢[PRAAx] le two (modulus R') := orbit_trace_scalar_modulus_nontrivial (sh p) (sh K) (sh d) (sh c) hp'
  have small := packed_generator_scalar_bound R' (sh K) (sh d) (sh a) (sh r) (sh t)
    (entry rows i) (entry cols j) q2 live fields.andE₂.andE₂ ri cj
  have cellRead : Δ ⊢[PRAAx] cell (orbitMinorTable G' (sh K) (sh d) (sh n) (sh w)) i j ≐
      cell G' (entry rows i) (entry cols j) := select_orbit_minor_at G' rows cols (sh n) i j hi hj
  have result := le_congr (entry_congr cellRead (.eqRefl zero)).eqSymm (.eqRefl one) small
  simpa only [Δ, sh, i, j, G, G', s, s', u, u', N', R, R', rows, cols, Syn.shift, subst_orbitMinorTable,
    subst_packOrbitGenerators, subst_orbitGeneratorMatrix, subst_orbitTraceScalarPacket, subst_momentProfile,
    subst_exponentCount, pw, subst_ap2, PTm.subst_mul] using result

private theorem count_le_size_factorial (n s : PTm k) (h : Γ ⊢[PRAAx] le n s) :
    Γ ⊢[PRAAx] le (count n) (factorial s) := by
  have all : Γ ⊢[PRAAx] .all (le (count (Syn.shift n)) (factorial (Syn.shift n + var 0))) := by
    ipra_qfind (le_QF _ _) [subst_le, subst_count, subst_factorial]
    · exact le_congr (.eqRefl _) (congrAp2 factF (add_zero n).eqSymm (.eqRefl zero)) (count_factorial_bound n)
    · let a := Syn.shift n + var 0
      have positive : Γ.map Fm.shift ⊢[PRAAx] le one (succ a) := Common.one_le_succ a
      have increase : Γ.map Fm.shift ⊢[PRAAx] le (factorial a) (factorial (succ a)) :=
        le_congr (by ipra_ring) (factorial_succ a).eqSymm (Common.mul_le_mul (le_refl (factorial a)) positive)
      have next : Γ.map Fm.shift ⊢[PRAAx] succ a ≐ Syn.shift n + succ (var 0) := by
        unfold a
        ipra_ring
      exact le_trans Prf.hyp0 (le_congr (.eqRefl _) (congrAp2 factF next.wk (.eqRefl zero)) increase.wk)
  have bound : Γ ⊢[PRAAx] le (count n) (factorial (n + monus s n)) := by
    simpa only [subst_le, subst_count, subst_factorial, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using all.allE (monus s n)
  exact le_congr (.eqRefl _) (congrAp2 factF (eq_add_of_le h).eqSymm (.eqRefl zero)) bound

/-- The actual search-selected determinant leaves enough working digits
for the requested quotient. The signed counts and their factorial caps
are derived from the original packed generator cells inside iPRA. -/
theorem computed_average_trace_headroom (p K d a r t c m : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hK : Γ ⊢[PRAAx] le one K)
    (hm : Γ ⊢[PRAAx] lt m (exponentCount (momentProfile K d))) :
    let s := pw K d
    let R := orbitTraceScalarPacket p K d c
    let n := orbitRank R one K d a r t s
    let w := orbitMinorSearch R one K d a r t n
    let D := orbitMinorCandidateDet R one K d a r t n w
    Γ ⊢[PRAAx] le (val p D + c) (orbitTraceWorkingPrecision K d c) := by
  intro s R n w D
  let q := modulus R
  let W := width R
  let T := productTable R one
  let U := unitVector R
  let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) s (s * exponentCount (momentProfile K d))
  let A := orbitMinorTable G K d n w
  let X := residueDeterminantPart false q T W U A n
  let Y := residueDeterminantPart true q T W U A n
  have hq : Γ ⊢[PRAAx] le two q := orbit_trace_scalar_modulus_nontrivial p K d c hp
  have fields := orbit_trace_scalar_packet_fields (Γ := Γ) p K d c
  have live : Γ ⊢[PRAAx] lt zero W :=
    lt_congr (.eqRefl _) fields.andE₂.andE₁.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have unit := le_congr (scalar_unit_coordinate R hq live fields.andE₂.andE₂).eqSymm (.eqRefl one) (le_refl one)
  have cells := selected_generator_scalar_bounds p K d a r t c n w m hp hK hm
  have dim : Γ ⊢[PRAAx] le n s := Common.monus_le_self s (orbitRankOffset R one K d a r t s)
  have countCap := count_le_size_factorial n s dim
  have xCap := le_trans (scalar_residue_determinant_parts_count_bound false R U A n hq fields.andE₂.andE₁ unit cells) countCap
  have yCap := le_trans (scalar_residue_determinant_parts_count_bound true R U A n hq fields.andE₂.andE₁ unit cells) countCap
  have balance := residue_determinant_signed_balance q T W U A n (le_trans le_one_two hq) live
  exact computed_average_trace_signed_headroom p K d a r t c X Y hp xCap yCap balance

/-- Recover the computed supported monomial trace at the full requested
precision from the trace of its original scalar matrix. -/
theorem computed_average_trace_reads_diagonal (p K d a r t f m c : PTm k)
    (hp : Γ ⊢[PRAAx] prime p)
    (hK : Γ ⊢[PRAAx] le one K) (ha : Γ ⊢[PRAAx] lt a K) (hr : Γ ⊢[PRAAx] lt r K)
    (hm : Γ ⊢[PRAAx] lt m (exponentCount (momentProfile K d))) :
    let P := momentProfile K d
    let A := residueWordVector (succ (succ d)) (K * K) (entry (exponentWords P) m)
    let h := orbitTraceWorkingPrecision K d c
    let R := orbitTraceScalarPacket p K d c
    let s := pw K d
    let E := monomialDualMatrix R K d r p h f m
    (Γ ⊢[PRAAx] lt (t + orbitRowMultiplicity K A a) (orbitRowMultiplicity K A r)) →
    (Γ ⊢[PRAAx] computedAverageMonomialTrace p K d a r t f m c ≐ rem (scalarMonomialTrace E s) (pw p c)) := by
  intro P A h R s E bad
  exact computed_average_trace_reads_diagonal_of_headroom p K d a r t f m c hp hK ha hr hm bad
    (computed_average_trace_headroom p K d a r t c m hp hK hm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageTraceHeadroom
