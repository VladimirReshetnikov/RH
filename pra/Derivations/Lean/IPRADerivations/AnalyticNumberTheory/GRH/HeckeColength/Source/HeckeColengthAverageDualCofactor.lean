import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitCofactor
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageDualSupport
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminantColumnScale

/-! The supported monomial dual columns have explicit coefficients in the
same selected orbit columns as the source generators. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageDualCofactor

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (positive_form power_positive divide_spec)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthAverageComputedTrace (orbitTraceScalarPacket orbit_trace_scalar_packet_fields
  orbit_trace_scalar_modulus_nontrivial)
open HeckeColengthAverageDualMatrix (monomialDualMatrix subst_monomialDualMatrix)
open HeckeColengthAverageDualSupport (monomial_dual_bad_row_weight_at)
open HeckeColengthAverageMomentWeight (momentProfile subst_momentProfile momentWeight subst_momentWeight)
open HeckeColengthAverageOrbitCofactor (orbitCramerWeightedSum computed_average_trace_generator_coefficient_sum
  orbitCramerCoefficient orbitCramerCoefficientFrom orbitCramerReplacementFrom subst_orbitCramerReplacementFrom
  orbit_cramer_replacement_from_at)
open HeckeColengthAverageOrbitGenerators (orbitGeneratorMatrix subst_orbitGeneratorMatrix)
open HeckeColengthAverageOrbitIncidence (orbitRowMultiplicity subst_orbitRowMultiplicity)
open HeckeColengthAverageOrbitMinorSearch (orbitMinorSearch orbitMinorCandidateDet orbitMinorRows subst_orbitMinorRows)
open HeckeColengthAverageOrbitRankSearch (orbitRank)
open HeckeColengthAverageSelectedTrace (packOrbitGenerators subst_packOrbitGenerators pack_orbit_generators_at)
open HeckeColengthExponentWords (exponentCount subst_exponentCount exponentWords subst_exponentWords)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueDeterminantColumnScale (scalar_residue_determinant_column_scale)
open HeckeColengthResidueSums (scalar_vector_at)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- In the shared packet the supported dual coordinate is exactly the
matching packed generator coordinate multiplied by the monomial weight. -/
theorem monomial_dual_packed_generator_at (R K d a r t p h f m i j : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus R)) (hl : Γ ⊢[PRAAx] lt zero (width R))
    (hK : Γ ⊢[PRAAx] le one K) (ha : Γ ⊢[PRAAx] lt a K) (hr : Γ ⊢[PRAAx] lt r K)
    (hi : Γ ⊢[PRAAx] lt i (pw K d)) (hj : Γ ⊢[PRAAx] lt j (pw K d))
    (hm : Γ ⊢[PRAAx] lt m (exponentCount (momentProfile K d))) :
    let P := momentProfile K d
    let N := exponentCount P
    let A := residueWordVector (succ (succ d)) (K * K) (entry (exponentWords P) m)
    let s := pw K d
    let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) s (s * N)
    let E := monomialDualMatrix R K d r p h f m
    let η := momentWeight K d m p h f
    (Γ ⊢[PRAAx] lt (t + orbitRowMultiplicity K A a) (orbitRowMultiplicity K A r)) →
    (Γ ⊢[PRAAx] entry (cell E i j) zero ≐ rem (η * entry (cell G i (N * j + m)) zero) (modulus R)) := by
  intro P N A s G E η bad
  let g := orbitGeneratorMatrix K d a r t
  let col := N * j + m
  let U := unitVector R
  let q := modulus R
  let x := cell g i col * entry U zero
  let y := entry (cell G i col) zero
  have qSucc := positive_form q hq
  have address : Γ ⊢[PRAAx] j * N + m ≐ col := congrAdd (mul_comm j N) (.eqRefl m)
  have colBound : Γ ⊢[PRAAx] lt col (s * N) :=
    lt_congr address (.eqRefl _) (Order.mul_add_lt_mul hj hm)
  have packed : Γ ⊢[PRAAx] y ≐ rem x q :=
    (entry_congr (pack_orbit_generators_at R g s (s * N) i col hi colBound) (.eqRefl zero)).eqTrans
      (scalar_vector_at q (width R) (cell g i col) U zero hl)
  have weighted : Γ ⊢[PRAAx] entry (cell E i j) zero ≐ rem (η * x) q :=
    (monomial_dual_bad_row_weight_at R K d a r t p h f m i j zero hK ha hr hi hj hm hl bad).eqTrans
      (congrAp2 remF (mul_assoc η (cell g i col) (entry U zero)) (.eqRefl q))
  exact weighted.eqTrans
    (rem_mul_congr qSucc (.eqRefl (rem η q)) (rem_eq_of_eq_rem qSucc packed).eqSymm)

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
  let col := N * j + m
  let y := entry (cell G i col) zero
  let z := orbitCramerWeightedSum R U G K d n w i col
  have q2 : Γ ⊢[PRAAx] le two q := orbit_trace_scalar_modulus_nontrivial p K d c hp
  have q1 := le_trans le_one_two q2
  have qSucc := positive_form q q1
  have dim : Γ ⊢[PRAAx] width R ≐ one := (orbit_trace_scalar_packet_fields p K d c).andE₂.andE₁
  have live : Γ ⊢[PRAAx] lt zero (width R) :=
    lt_congr (.eqRefl _) dim.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have address : Γ ⊢[PRAAx] j * N + m ≐ col := congrAdd (mul_comm j N) (.eqRefl m)
  have colBound : Γ ⊢[PRAAx] lt col (s * N) :=
    lt_congr address (.eqRefl _) (Order.mul_add_lt_mul hj hm)
  have scalar := monomial_dual_packed_generator_at R K d a r t p h f m i j q1 live hK ha hr hi hj hm bad
  have dual : Γ ⊢[PRAAx] rem (entry (cell E i j) zero) q ≐ rem (η * y) q :=
    rem_eq_of_eq_rem qSucc scalar
  have cramer : Γ ⊢[PRAAx] rem (y * D) q ≐ rem z q :=
    computed_average_trace_generator_coefficient_sum p K d a r t c i col hp hi colBound
  exact (rem_mul_congr qSucc dual (.eqRefl (rem D q))).eqTrans
    ((congrAp2 remF (mul_assoc η y D) (.eqRefl q)).eqTrans
      (rem_mul_congr qSucc (.eqRefl (rem η q)) cramer))

/-- Replacing a selected minor column by the sampled supported dual
column gives the monomial weight times the matching Cramer coefficient. -/
theorem sampled_dual_cramer_coefficient (R K d a r t p h f m n w j v : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one)
    (hK : Γ ⊢[PRAAx] le one K) (ha : Γ ⊢[PRAAx] lt a K) (hr : Γ ⊢[PRAAx] lt r K)
    (hj : Γ ⊢[PRAAx] lt j (pw K d)) (hv : Γ ⊢[PRAAx] lt v n)
    (hm : Γ ⊢[PRAAx] lt m (exponentCount (momentProfile K d))) :
    let P := momentProfile K d
    let N := exponentCount P
    let A := residueWordVector (succ (succ d)) (K * K) (entry (exponentWords P) m)
    let s := pw K d
    let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) s (s * N)
    let E := monomialDualMatrix R K d r p h f m
    let η := momentWeight K d m p h f
    let U := unitVector R
    (Γ ⊢[PRAAx] lt (t + orbitRowMultiplicity K A a) (orbitRowMultiplicity K A r)) →
    (Γ ⊢[PRAAx] orbitCramerCoefficientFrom R U G E K d n w j v ≐
      rem (η * orbitCramerCoefficient R U G K d n w (N * j + m) v) (modulus R)) := by
  intro P N A s G E η U bad
  let q := modulus R
  let col := N * j + m
  let rows := orbitMinorRows K d n w
  change Γ ⊢[PRAAx] orbitCramerCoefficientFrom R U G E K d n w j v ≐
    rem (η * orbitCramerCoefficient R U G K d n w col v) q
  refine scalar_residue_determinant_column_scale R U
    (orbitCramerReplacementFrom G E K d n w j v) (orbitCramerReplacementFrom G G K d n w col v)
    n v η hq hD hv (.allI (.impI ?_))
  let x : PTm (k+1) := var 0
  let sh := fun (z : PTm k) => Syn.shift z
  let Δ := lt x (sh n) :: Γ.map Fm.shift
  have hx : Δ ⊢[PRAAx] lt x (sh n) := Prf.hyp0
  have hK' : Δ ⊢[PRAAx] le one (sh K) := (Order.shift_one_le hK).wk
  have ha' : Δ ⊢[PRAAx] lt (sh a) (sh K) := (Order.shift_lt ha).wk
  have hr' : Δ ⊢[PRAAx] lt (sh r) (sh K) := (Order.shift_lt hr).wk
  have hj' : Δ ⊢[PRAAx] lt (sh j) (pw (sh K) (sh d)) := by
    simpa only [Δ, sh, Syn.shift, pw, subst_ap2] using (Order.shift_lt hj).wk
  have hm' : Δ ⊢[PRAAx] lt (sh m) (exponentCount (momentProfile (sh K) (sh d))) := by
    simpa only [Δ, sh, P, N, Syn.shift, subst_exponentCount, subst_momentProfile] using (Order.shift_lt hm).wk
  have hq' : Δ ⊢[PRAAx] le one (modulus (sh R)) := by
    simpa only [Δ, sh, Syn.shift, modulus, subst_fstT] using (Order.shift_one_le (le_trans le_one_two hq)).wk
  have hD0 : Γ ⊢[PRAAx] lt zero (width R) :=
    lt_congr (.eqRefl _) hD.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have live : Δ ⊢[PRAAx] lt zero (width (sh R)) := by
    simpa only [Δ, sh, Syn.shift, width, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero] using
      (Order.shift_lt hD0).wk
  let A' := residueWordVector (succ (succ (sh d))) (sh K * sh K)
    (entry (exponentWords (momentProfile (sh K) (sh d))) (sh m))
  have bad' : Δ ⊢[PRAAx] lt (sh t + orbitRowMultiplicity (sh K) A' (sh a))
      (orbitRowMultiplicity (sh K) A' (sh r)) := by
    simpa only [Δ, sh, A, A', P, Syn.shift, PTm.subst_add, PTm.subst_mul, subst_orbitRowMultiplicity,
      residueWordVector, subst_digitRows, subst_entry, subst_exponentWords, subst_momentProfile,
      ConciseIPRA.PTm.subst_succ] using (Order.shift_lt bad).wk
  let s' := pw (sh K) (sh d)
  let label := rem (sh w) (pw s' (sh n))
  let i := entry (orbitMinorRows (sh K) (sh d) (sh n) (sh w)) x
  have hi : Δ ⊢[PRAAx] lt i s' :=
    lt_congr (residue_word_vector_at s' (sh n) label x hx).eqSymm (.eqRefl s')
      (divide_spec s' (quo label (pw s' x)) (power_positive (sh K) (sh d) hK')).andE₂
  have support := monomial_dual_packed_generator_at (sh R) (sh K) (sh d) (sh a) (sh r) (sh t) (sh p)
    (sh h) (sh f) (sh m) i (sh j) hq' live hK' ha' hr' hi hj' hm' bad'
  have row : Δ ⊢[PRAAx] entry (cell (sh E) (entry (sh rows) x) (sh j)) zero ≐
      rem (sh η * entry (cell (sh G) (entry (sh rows) x) (sh col)) zero) (sh q) := by
    simpa only [Δ, sh, E, G, s, N, P, q, η, col, rows, i, Syn.shift, subst_monomialDualMatrix,
      subst_orbitMinorRows, subst_packOrbitGenerators, subst_orbitGeneratorMatrix, subst_momentWeight,
      subst_exponentCount, subst_momentProfile, modulus, subst_fstT, PTm.subst_add, PTm.subst_mul, pw,
      subst_ap2] using support
  refine .allI (.impI ?_)
  let y : PTm (k+2) := var 0
  let sh₂ := fun (z : PTm k) => Syn.shift (sh z)
  let Λ := lt y (sh₂ n) :: Δ.map Fm.shift
  let x' := Syn.shift x
  have hx' : Λ ⊢[PRAAx] lt x' (sh₂ n) := (Order.shift_lt hx).wk
  have hy : Λ ⊢[PRAAx] lt y (sh₂ n) := Prf.hyp0
  let rowLabel := entry (orbitMinorRows (sh₂ K) (sh₂ d) (sh₂ n) (sh₂ w)) x'
  have row' : Λ ⊢[PRAAx] entry (cell (sh₂ E) rowLabel (sh₂ j)) zero ≐
      rem (sh₂ η * entry (cell (sh₂ G) rowLabel (sh₂ col)) zero) (sh₂ q) := by
    simpa only [Λ, sh₂, sh, x', rowLabel, rows, Fm.shift, Fm.subst_eq, Syn.shift, subst_cell, subst_entry,
      subst_orbitMinorRows, rem, subst_ap2, PTm.subst_mul, ConciseIPRA.PTm.subst_zero] using row.shift.wk
  have left := orbit_cramer_replacement_from_at (sh₂ G) (sh₂ E) (sh₂ K) (sh₂ d) (sh₂ n)
    (sh₂ w) (sh₂ j) (sh₂ v) x' y hx' hy
  have right := orbit_cramer_replacement_from_at (sh₂ G) (sh₂ G) (sh₂ K) (sh₂ d) (sh₂ n)
    (sh₂ w) (sh₂ col) (sh₂ v) x' y hx' hy
  refine .andI (.impI ?_) (.impI ?_)
  · have eq : (y ≐ sh₂ v) :: Λ ⊢[PRAAx] y ≐ sh₂ v := Prf.hyp0
    have l := entry_congr (left.wk.eqTrans (sel_one (eqb_of_eq eq))) (.eqRefl zero)
    have r := entry_congr (right.wk.eqTrans (sel_one (eqb_of_eq eq))) (.eqRefl zero)
    have result := l.eqTrans
      (row'.wk.eqTrans (congrAp2 remF (congrMul (.eqRefl (sh₂ η)) r.eqSymm) (.eqRefl (sh₂ q))))
    simpa only [Λ, Δ, sh₂, sh, x, x', y, q, Syn.shift, subst_orbitCramerReplacementFrom, rem] using result
  · have ne : neg (y ≐ sh₂ v) :: Λ ⊢[PRAAx] neg (y ≐ sh₂ v) := Prf.hyp0
    have l := left.wk.eqTrans (sel_zero (eqb_of_ne ne))
    have r := right.wk.eqTrans (sel_zero (eqb_of_ne ne))
    simpa only [Λ, Δ, sh₂, sh, x, x', y, Syn.shift, subst_orbitCramerReplacementFrom] using
      entry_congr (l.eqTrans r.eqSymm) (.eqRefl zero)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageDualCofactor
