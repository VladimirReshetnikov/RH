import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageDualTraceContraction
import IPRADerivations.Foundations.CrtCoprime
import IPRADerivations.Combinatorics.LegendreFact

/-! Lower the working-modulus comparison to the precision consumed by
the actual quotient. A bounded signed determinant balance supplies the
valuation bound through the literal remainder arithmetic. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageTraceHeadroom

open_ipra exports
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open LeanProofs.IPRA.Foundations.CrtCoprime (rem_down)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val val_dvd pw_pos' lt_pw)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_trans')
open HeckeColengthAverageComputedTrace (orbitTraceWorkingPrecision orbitTraceScalarPacket
  orbit_trace_scalar_packet_fields orbit_trace_scalar_modulus_nontrivial computedAverageMonomialTrace computed_average_trace_reads_of_payment
  computed_average_trace_denominator_nonzero)
open HeckeColengthAverageDualMatrix (monomialDualMatrix)
open HeckeColengthAverageDualTraceContraction (scalarMonomialTrace computed_average_trace_numerator_diagonal)
open HeckeColengthAverageMomentWeight (momentProfile)
open HeckeColengthAverageOrbitBorder (orbitMinorTable)
open HeckeColengthAverageOrbitGenerators (orbitGeneratorMatrix)
open HeckeColengthAverageOrbitIncidence (orbitRowMultiplicity)
open HeckeColengthAverageOrbitMinorSearch (orbitMinorRows orbitMinorColumns orbitMinorCandidateDet orbitMinorSearch)
open HeckeColengthAverageOrbitRankSearch (orbitRank)
open HeckeColengthAverageSelectedTrace (selectedAverageTraceNumerator packOrbitGenerators)
open HeckeColengthExponentWords (exponentWords exponentCount)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueDeterminant (residue_determinant_coordinate_reduced)
open HeckeColengthSelectedDeterminant (residueWordVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageTraceHeadroom
