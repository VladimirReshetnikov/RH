import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitCofactor
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageDualSupport

/-! The supported monomial dual columns have explicit coefficients in the
same selected orbit columns as the source generators. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageDualCofactor

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (positive_form)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthAverageComputedTrace (orbitTraceScalarPacket orbit_trace_scalar_packet_fields
  orbit_trace_scalar_modulus_nontrivial)
open HeckeColengthAverageDualMatrix (monomialDualMatrix)
open HeckeColengthAverageDualSupport (monomial_dual_bad_row_weight_at)
open HeckeColengthAverageMomentWeight (momentProfile momentWeight)
open HeckeColengthAverageOrbitCofactor (orbitCramerWeightedSum computed_average_trace_generator_coefficient_sum)
open HeckeColengthAverageOrbitGenerators (orbitGeneratorMatrix)
open HeckeColengthAverageOrbitIncidence (orbitRowMultiplicity)
open HeckeColengthAverageOrbitMinorSearch (orbitMinorSearch orbitMinorCandidateDet)
open HeckeColengthAverageOrbitRankSearch (orbitRank)
open HeckeColengthAverageSelectedTrace (packOrbitGenerators pack_orbit_generators_at)
open HeckeColengthExponentWords (exponentCount exponentWords)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueSums (scalar_vector_at)
open HeckeColengthSelectedDeterminant (residueWordVector)

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Scaling the supported original dual entry by the selected determinant
gives the selected orbit column combination with the exact monomial weight. -/
theorem computed_average_trace_dual_coefficient_sum (p K d a r t c h f m i j : PTm k)
    (hp : Γ ⊢[PRAAx] prime p)
    (hK : Γ ⊢[PRAAx] le one K) (ha : Γ ⊢[PRAAx] lt a K) (hr : Γ ⊢[PRAAx] lt r K)
    (hi : Γ ⊢[PRAAx] lt i (pw K d)) (hj : Γ ⊢[PRAAx] lt j (pw K d))
    (hm : Γ ⊢[PRAAx] lt m (exponentCount (momentProfile K d))) :
    let P := momentProfile K d
    let N := exponentCount P
    let A := residueWordVector (succ (succ d)) (K * K) (entry (exponentWords P) m)
    let R := orbitTraceScalarPacket p K d c
    let q := modulus R
    let U := unitVector R
    let s := pw K d
    let n := orbitRank R one K d a r t s
    let w := orbitMinorSearch R one K d a r t n
    let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) s (s * N)
    let D := orbitMinorCandidateDet R one K d a r t n w
    let E := monomialDualMatrix R K d r p h f m
    let η := momentWeight K d m p h f
    (Γ ⊢[PRAAx] lt (t + orbitRowMultiplicity K A a) (orbitRowMultiplicity K A r)) →
    (Γ ⊢[PRAAx] rem (entry (cell E i j) zero * D) q ≐
      rem (η * orbitCramerWeightedSum R U G K d n w i (N * j + m)) q) := by
  intro P N A R q U s n w G D E η bad
  let g := orbitGeneratorMatrix K d a r t
  let col := N * j + m
  let x := cell g i col * entry U zero
  let y := entry (cell G i col) zero
  let z := orbitCramerWeightedSum R U G K d n w i col
  have q2 : Γ ⊢[PRAAx] le two q := orbit_trace_scalar_modulus_nontrivial p K d c hp
  have qSucc := positive_form q (le_trans le_one_two q2)
  have dim : Γ ⊢[PRAAx] width R ≐ one := (orbit_trace_scalar_packet_fields p K d c).andE₂.andE₁
  have live : Γ ⊢[PRAAx] lt zero (width R) :=
    lt_congr (.eqRefl _) dim.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have address : Γ ⊢[PRAAx] j * N + m ≐ col := congrAdd (mul_comm j N) (.eqRefl m)
  have colBound : Γ ⊢[PRAAx] lt col (s * N) :=
    lt_congr address (.eqRefl _) (Order.mul_add_lt_mul hj hm)
  have packed : Γ ⊢[PRAAx] y ≐ rem x q :=
    (entry_congr (pack_orbit_generators_at R g s (s * N) i col hi colBound) (.eqRefl zero)).eqTrans
      (scalar_vector_at q (width R) (cell g i col) U zero live)
  have weighted : Γ ⊢[PRAAx] entry (cell E i j) zero ≐ rem (η * x) q :=
    (monomial_dual_bad_row_weight_at R K d a r t p h f m i j zero hK ha hr hi hj hm live bad).eqTrans
      (congrAp2 remF (mul_assoc η (cell g i col) (entry U zero)) (.eqRefl q))
  have dual : Γ ⊢[PRAAx] rem (entry (cell E i j) zero) q ≐ rem (η * y) q :=
    (rem_eq_of_eq_rem qSucc weighted).eqTrans
      (rem_mul_congr qSucc (.eqRefl (rem η q)) (rem_eq_of_eq_rem qSucc packed).eqSymm)
  have cramer : Γ ⊢[PRAAx] rem (y * D) q ≐ rem z q :=
    computed_average_trace_generator_coefficient_sum p K d a r t c i col hp hi colBound
  exact (rem_mul_congr qSucc dual (.eqRefl (rem D q))).eqTrans
    ((congrAp2 remF (mul_assoc η y D) (.eqRefl q)).eqTrans
      (rem_mul_congr qSucc (.eqRefl (rem η q)) cramer))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageDualCofactor
