import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageDualCofactor
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageTraceNumeratorContraction

/-! Contract the transposed numerator sum against the diagonal of the
original supported monomial action. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageDualTraceContraction

open_ipra exports
open LeanProofs.IPRA (pB colB pB_at inst2_colB congrInst3)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_spec power_positive)
open HeckeColengthAverageComputedTrace (orbitTraceScalarPacket subst_orbitTraceScalarPacket orbitTraceWorkingPrecision
  subst_orbitTraceWorkingPrecision orbit_trace_scalar_packet_fields orbit_trace_scalar_modulus_nontrivial)
open HeckeColengthAverageDualCofactor (sampled_dual_cramer_coefficient computed_average_trace_dual_coefficient_sum)
open HeckeColengthAverageDualMatrix (monomialDualMatrix subst_monomialDualMatrix)
open HeckeColengthAverageMomentWeight (momentWeight subst_momentWeight momentProfile subst_momentProfile)
open HeckeColengthAverageOrbitCofactor (orbitCramerWeightedBody orbitCramerWeightedData subst_orbitCramerWeightedData
  orbitCramerWeightedSum orbit_cramer_weighted_body_at)
open HeckeColengthAverageOrbitGenerators (orbitGeneratorMatrix subst_orbitGeneratorMatrix)
open HeckeColengthAverageOrbitIncidence (orbitRowMultiplicity subst_orbitRowMultiplicity)
open HeckeColengthAverageOrbitMinorSearch (orbitMinorRows orbitMinorColumns subst_orbitMinorColumns
  orbitMinorSearch subst_orbitMinorSearch orbitMinorCandidateDet subst_orbitMinorCandidateDet)
open HeckeColengthAverageOrbitRankSearch (orbitRank subst_orbitRank)
open HeckeColengthAverageSelectedTrace (packOrbitGenerators subst_packOrbitGenerators selectedAverageTraceNumerator)
open HeckeColengthAverageTraceColumnContraction (product_cramer_summand_scale)
open HeckeColengthAverageTraceNumeratorContraction (traceProductBody traceProductData subst_traceProductData
  trace_product_body_at orbit_trace_product_numerator_transposed)
open HeckeColengthExponentWords (exponentCount subst_exponentCount exponentWords subst_exponentWords)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalJetResidueProducts (rem_sum_factor)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem selected_column_bound (K d n w v : PTm k)
    (hu : Γ ⊢[PRAAx] le one (pw K d * exponentCount (momentProfile K d)))
    (hv : Γ ⊢[PRAAx] lt v n) :
    Γ ⊢[PRAAx] lt (entry (orbitMinorColumns K d n w) v) (pw K d * exponentCount (momentProfile K d)) := by
  let s := pw K d
  let u := s * exponentCount (momentProfile K d)
  let z := quo w (pw s n)
  exact lt_congr (residue_word_vector_at u n z v hv).eqSymm (.eqRefl u)
    (divide_spec u (quo z (pw u v)) hu).andE₂

private theorem generator_columns_positive (K d m : PTm k) (hK : Γ ⊢[PRAAx] le one K)
    (hm : Γ ⊢[PRAAx] lt m (exponentCount (momentProfile K d))) :
    Γ ⊢[PRAAx] le one (pw K d * exponentCount (momentProfile K d)) :=
  Common.one_le_mul _ _ (power_positive K d hK) (le_trans (Order.succ_le_succ (zero_le m)) hm)

/-- At one live tensor index the transposed inner sum is the original
selected-generator row paired with the supported dual Cramer coefficients. -/
theorem supported_trace_inner_sum (R K d a r t p h f m n w b : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one)
    (hK : Γ ⊢[PRAAx] le one K) (ha : Γ ⊢[PRAAx] lt a K) (hr : Γ ⊢[PRAAx] lt r K)
    (hb : Γ ⊢[PRAAx] lt b (pw K d)) (hm : Γ ⊢[PRAAx] lt m (exponentCount (momentProfile K d))) :
    let N := exponentCount (momentProfile K d)
    let A := residueWordVector (succ (succ d)) (K * K) (entry (exponentWords (momentProfile K d)) m)
    let s := pw K d
    let u := s * N
    let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) s u
    let E := monomialDualMatrix R K d r p h f m
    let η := momentWeight K d m p h f
    let U := unitVector R
    let tr := traceProductData R U E G K d n w u
    (Γ ⊢[PRAAx] lt (t + orbitRowMultiplicity K A a) (orbitRowMultiplicity K A r)) →
    (Γ ⊢[PRAAx] rem (inst2 (pB traceProductBody) b (pairT n tr)) (modulus R) ≐
      rem (η * orbitCramerWeightedSum R U G K d n w b (N*b+m)) (modulus R)) := by
  intro N A s u G E η U tr bad
  let q := modulus R
  let c := N*b+m
  let wr := orbitCramerWeightedData R U G K d n w b c
  refine (congrAp2 remF (pB_at traceProductBody b n tr) (.eqRefl q)).eqTrans
    (rem_sum_factor (colB traceProductBody) orbitCramerWeightedBody n q η (pairT b tr) wr
      (le_trans le_one_two hq) (.allI (.impI ?_)))
  let sh := fun (z : PTm k) => Syn.shift z
  let v : PTm (k+1) := var 0
  let Δ := lt v (sh n) :: Γ.map Fm.shift
  let q' := modulus (sh R)
  let U' := unitVector (sh R)
  let η' := momentWeight (sh K) (sh d) (sh m) (sh p) (sh h) (sh f)
  let s' := pw (sh K) (sh d)
  let P' := momentProfile (sh K) (sh d)
  let N' := exponentCount P'
  let u' := s' * N'
  let G' := packOrbitGenerators (sh R) (orbitGeneratorMatrix (sh K) (sh d) (sh a) (sh r) (sh t)) s' u'
  let E' := monomialDualMatrix (sh R) (sh K) (sh d) (sh r) (sh p) (sh h) (sh f) (sh m)
  let c' := N' * sh b + sh m
  let j' := entry (orbitMinorColumns (sh K) (sh d) (sh n) (sh w)) v
  let tr' := traceProductData (sh R) U' E' G' (sh K) (sh d) (sh n) (sh w) u'
  let A' := residueWordVector (succ (succ (sh d))) (sh K * sh K) (entry (exponentWords P') (sh m))
  have hv : Δ ⊢[PRAAx] lt v (sh n) := Prf.hyp0
  have hq' : Δ ⊢[PRAAx] le two q' := by
    simpa only [Δ, q', sh, Fm.shift, subst_le, Syn.shift, modulus, subst_fstT, two, one,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hq.shift.wk
  have hD' : Δ ⊢[PRAAx] width (sh R) ≐ one := by
    simpa only [Δ, sh, Fm.shift, Fm.subst_eq, Syn.shift, width, subst_fstT, subst_sndT, one,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hD.shift.wk
  have hK' : Δ ⊢[PRAAx] le one (sh K) := (Order.shift_one_le hK).wk
  have ha' : Δ ⊢[PRAAx] lt (sh a) (sh K) := (Order.shift_lt ha).wk
  have hr' : Δ ⊢[PRAAx] lt (sh r) (sh K) := (Order.shift_lt hr).wk
  have hb' : Δ ⊢[PRAAx] lt (sh b) s' := by
    simpa only [Δ, s', sh, Syn.shift, pw, subst_ap2] using (Order.shift_lt hb).wk
  have hm' : Δ ⊢[PRAAx] lt (sh m) N' := by
    simpa only [Δ, N', P', sh, Syn.shift, subst_exponentCount, subst_momentProfile] using (Order.shift_lt hm).wk
  have bad' : Δ ⊢[PRAAx] lt (sh t + orbitRowMultiplicity (sh K) A' (sh a))
      (orbitRowMultiplicity (sh K) A' (sh r)) := by
    simpa only [Δ, sh, A, A', P', Syn.shift, PTm.subst_add, PTm.subst_mul, subst_orbitRowMultiplicity, residueWordVector,
      subst_digitRows, subst_entry, subst_exponentWords, subst_momentProfile, ConciseIPRA.PTm.subst_succ] using
      (Order.shift_lt bad).wk
  have hj := selected_column_bound (sh K) (sh d) (sh n) (sh w) v
    (generator_columns_positive (sh K) (sh d) (sh m) hK' hm') hv
  have left : Δ ⊢[PRAAx] inst2 (colB traceProductBody) v (pairT (sh b) tr') ≐ inst3 traceProductBody v (sh b) tr' := by
    rw [inst2_colB]
    exact congrInst3 traceProductBody (.eqRefl v) (fst_pair (sh b) tr') (snd_pair (sh b) tr')
  have term := trace_product_body_at (Γ := Δ) (sh R) U' E' G' (sh K) (sh d) (sh n) (sh w) u' v (sh b)
  have scalar := product_cramer_summand_scale (sh R) U' E' G' (sh K) (sh d) (sh n) (sh w)
    u' j' v (sh b) hq' hD' (power_positive (sh K) (sh d) hK') hj hv
  have sample := sampled_dual_cramer_coefficient (sh R) (sh K) (sh d) (sh a) (sh r) (sh t) (sh p)
    (sh h) (sh f) (sh m) (sh n) (sh w) (sh b) v hq' hD' hK' ha' hr' hb' hv hm' bad'
  have weight := orbit_cramer_weighted_body_at (Γ := Δ) (sh R) U' G' (sh K) (sh d) (sh n) (sh w) (sh b) c' v
  let g := entry (cell G' (sh b) j') zero
  let det := HeckeColengthAverageOrbitCofactor.orbitCramerCoefficient (sh R) U' G' (sh K) (sh d) (sh n) (sh w) c' v
  have pos := Common.pos_of_one_le (le_trans le_one_two hq')
  have product := (rem_mul_congr pos (.eqRefl (rem g q')) (rem_eq_of_eq_rem pos sample)).eqTrans
    (congrAp2 remF (show Δ ⊢[PRAAx] g * (η' * det) ≐ η' * (g * det) by ipra_ring) (.eqRefl q'))
  have result := (rem_eq_of_eq_rem pos (left.eqTrans (term.eqTrans scalar))).eqTrans
    (product.eqTrans (congrAp2 remF (congrMul (.eqRefl η') weight.eqSymm) (.eqRefl q')))
  simpa only [Δ, sh, v, q, q', tr, tr', wr, c, c', η, η', U, U', G, G', E, E', s, s', u, u', N, N', P', Syn.shift,
    subst_pairT, subst_orbitCramerWeightedData, subst_traceProductData, subst_exponentCount, subst_momentProfile,
    subst_momentWeight, subst_monomialDualMatrix, subst_packOrbitGenerators, subst_orbitGeneratorMatrix,
    modulus, width, unitVector, unitWord, residueWordVector, subst_digitRows, subst_fstT, subst_sndT, pw, subst_ap2,
    PTm.subst_mul, PTm.subst_add] using result

private def scalarDiagonalBody : PTm 2 := entry (cell (var 1) (var 0) (var 0)) zero

/-- The ordinary trace of the original scalar monomial action. -/
def scalarMonomialTrace (E s : PTm k) : PTm k := ap2 (sumF scalarDiagonalBody) s E

/-- At the actual search-selected minor, the original dual trace
numerator pays its determinant times the ordinary trace of the action
at the working modulus. -/
theorem computed_average_trace_numerator_diagonal (p K d a r t f m c : PTm k)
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
    let rows := orbitMinorRows K d n w
    let cols := orbitMinorColumns K d n w
    let E := monomialDualMatrix R K d r p h f m
    let D := orbitMinorCandidateDet R one K d a r t n w
    (Γ ⊢[PRAAx] lt (t + orbitRowMultiplicity K A a) (orbitRowMultiplicity K A r)) →
    (Γ ⊢[PRAAx] selectedAverageTraceNumerator R one K d a r t p h f m rows cols n zero ≐
      rem (D * scalarMonomialTrace E s) (modulus R)) := by
  intro P A h R s n w rows cols E D bad
  let U := unitVector R
  let q := modulus R
  let u := s * exponentCount P
  let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) s u
  let tr := traceProductData R U E G K d n w u
  have hq := orbit_trace_scalar_modulus_nontrivial p K d c hp
  have q1 : Γ ⊢[PRAAx] le one q := le_trans le_one_two hq
  have hD : Γ ⊢[PRAAx] width R ≐ one := (orbit_trace_scalar_packet_fields p K d c).andE₂.andE₁
  have live : Γ ⊢[PRAAx] lt zero (width R) :=
    lt_congr (.eqRefl _) hD.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have hs := power_positive K d hK
  have colsLive : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift n) ⟶
      lt (entry (Syn.shift cols) (var 0)) (Syn.shift u)) := by
    refine .allI (.impI ?_)
    let v : PTm (k+1) := var 0
    let Δ := lt v (Syn.shift n) :: Γ.map Fm.shift
    have hu' : Δ ⊢[PRAAx] le one (pw (Syn.shift K) (Syn.shift d) *
        exponentCount (momentProfile (Syn.shift K) (Syn.shift d))) := by
      simpa only [Δ, Syn.shift, pw, subst_ap2, PTm.subst_mul, subst_exponentCount, subst_momentProfile] using
        (Order.shift_one_le (generator_columns_positive K d m hK hm)).wk
    have read := selected_column_bound (Syn.shift K) (Syn.shift d) (Syn.shift n) (Syn.shift w) v hu'
      (Prf.hyp0 : Δ ⊢[PRAAx] lt v (Syn.shift n))
    simpa only [Δ, v, cols, u, s, P, Syn.shift, subst_orbitMinorColumns, subst_exponentCount,
      subst_momentProfile, pw, subst_ap2, PTm.subst_mul] using read
  have transposed : Γ ⊢[PRAAx] selectedAverageTraceNumerator R one K d a r t p h f m rows cols n zero ≐
      rem (ap2 (sumF (pB traceProductBody)) s (pairT n tr)) q :=
    orbit_trace_product_numerator_transposed R U E G K d n w u q1 live hs colsLive
  refine transposed.eqTrans
    (rem_sum_factor (pB traceProductBody) scalarDiagonalBody s q D (pairT n tr) E q1 (.allI (.impI ?_)))
  let sh := fun (z : PTm k) => Syn.shift z
  let b : PTm (k+1) := var 0
  let Δ := lt b (sh s) :: Γ.map Fm.shift
  let s' := pw (sh K) (sh d)
  let h' := orbitTraceWorkingPrecision (sh K) (sh d) (sh c)
  let R' := orbitTraceScalarPacket (sh p) (sh K) (sh d) (sh c)
  let q' := modulus R'
  let n' := orbitRank R' one (sh K) (sh d) (sh a) (sh r) (sh t) s'
  let w' := orbitMinorSearch R' one (sh K) (sh d) (sh a) (sh r) (sh t) n'
  let E' := monomialDualMatrix R' (sh K) (sh d) (sh r) (sh p) h' (sh f) (sh m)
  let D' := orbitMinorCandidateDet R' one (sh K) (sh d) (sh a) (sh r) (sh t) n' w'
  let P' := momentProfile (sh K) (sh d)
  let A' := residueWordVector (succ (succ (sh d))) (sh K * sh K) (entry (exponentWords P') (sh m))
  have hp' : Δ ⊢[PRAAx] prime (sh p) := by
    simpa only [Δ, sh, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.wk
  have hq' : Δ ⊢[PRAAx] le two q' := orbit_trace_scalar_modulus_nontrivial (sh p) (sh K) (sh d) (sh c) hp'
  have hD' : Δ ⊢[PRAAx] width R' ≐ one :=
    (orbit_trace_scalar_packet_fields (sh p) (sh K) (sh d) (sh c)).andE₂.andE₁
  have hK' : Δ ⊢[PRAAx] le one (sh K) := (Order.shift_one_le hK).wk
  have ha' : Δ ⊢[PRAAx] lt (sh a) (sh K) := (Order.shift_lt ha).wk
  have hr' : Δ ⊢[PRAAx] lt (sh r) (sh K) := (Order.shift_lt hr).wk
  have hm' : Δ ⊢[PRAAx] lt (sh m) (exponentCount P') := by
    simpa only [Δ, sh, P', Syn.shift, subst_exponentCount, subst_momentProfile] using (Order.shift_lt hm).wk
  have hb : Δ ⊢[PRAAx] lt b s' := by
    simpa only [Δ, sh, s, s', Syn.shift, pw, subst_ap2] using (Prf.hyp0 : Δ ⊢[PRAAx] lt b (sh s))
  have bad' : Δ ⊢[PRAAx] lt (sh t + orbitRowMultiplicity (sh K) A' (sh a))
      (orbitRowMultiplicity (sh K) A' (sh r)) := by
    simpa only [Δ, sh, A, A', P, P', Syn.shift, PTm.subst_add, PTm.subst_mul, subst_orbitRowMultiplicity,
      residueWordVector, subst_digitRows, subst_entry, subst_exponentWords, subst_momentProfile,
      ConciseIPRA.PTm.subst_succ] using (Order.shift_lt bad).wk
  have row := supported_trace_inner_sum R' (sh K) (sh d) (sh a) (sh r) (sh t) (sh p) h' (sh f) (sh m)
    n' w' b hq' hD' hK' ha' hr' hb hm' bad'
  have diagonal := computed_average_trace_dual_coefficient_sum (sh p) (sh K) (sh d) (sh a) (sh r) (sh t) (sh c)
    h' (sh f) (sh m) b b hp' hK' ha' hr' hb hb hm' bad'
  have readDiag : Δ ⊢[PRAAx] inst2 scalarDiagonalBody b E' ≐ entry (cell E' b b) zero := by
    simp only [scalarDiagonalBody, inst2, subst_entry, subst_cell, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, ConciseIPRA.PTm.subst_zero]
    exact .eqRefl _
  have result := row.eqTrans (diagonal.eqSymm.eqTrans
    (congrAp2 remF ((mul_comm (entry (cell E' b b) zero) D').eqTrans
      (congrMul (.eqRefl D') readDiag.eqSymm)) (.eqRefl q')))
  simpa only [Δ, sh, b, s, s', h, h', R, R', q, q', n, n', w, w', E, E', D, D', U, G, u, P, P', tr, Syn.shift,
    subst_pairT, subst_traceProductData, subst_orbitTraceWorkingPrecision, subst_orbitTraceScalarPacket,
    subst_orbitRank, subst_orbitMinorSearch, subst_orbitMinorCandidateDet, subst_monomialDualMatrix,
    subst_packOrbitGenerators, subst_orbitGeneratorMatrix, subst_exponentCount, subst_momentProfile,
    modulus, width, unitVector, unitWord, residueWordVector, subst_digitRows, subst_fstT, subst_sndT, pw, subst_ap2,
    PTm.subst_mul, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageDualTraceContraction
