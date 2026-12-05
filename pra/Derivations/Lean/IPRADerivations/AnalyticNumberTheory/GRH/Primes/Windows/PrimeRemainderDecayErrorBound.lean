import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderObservedEntryFold
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalLogWeight

/-! Dyadic bounds for the sampled and rounding parts of the first-entry error. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDecayErrorBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open RawCharacterFractionalLogWeight (stride)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt psi_le)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open LeanProofs.IPRA.AnalyticNumberTheory.LcmUpto (LamB Psi inst2_LamB)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue twisted_residue_le_two)
open PrimeRemainderObservedEntryFold (Observation decayComponentBody decay_component_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (p : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt p x) = scalarAt p (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem binary_length_le_of_le_pow (N B : PTm n) (h : Γ ⊢[PRAAx] le N (unit B)) :
    Γ ⊢[PRAAx] le (binaryLength N) B := by
  exact (lt_or_le B (binaryLength N)).orE
    (.botE _ (.impE (GaussianRootSchedule.binary_length_minimal N B Prf.hyp0) h.wk)) Prf.hyp0

/-- One dyadic block pays a logarithm of any requested order while
retaining another geometric factor in the block number. -/
theorem sampled_row_bound (K b k r N : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hA : Γ ⊢[PRAAx] le (unit (r*stride k b)) N)
    (hB : Γ ⊢[PRAAx] le N (unit (succ r*stride k b))) :
    Γ ⊢[PRAAx] le ((N*unit r)*rootWeight K (succ b) b N*pw (binaryLength N+two) k)
      (pw (stride k b+two) k*unit K) := by
  let C := pw (stride k b+two) k
  let J := r*succ k
  let w := rootWeight K (succ b) b N
  let L := pw (binaryLength N+two) k
  have hJ : Γ ⊢[PRAAx] le (unit (J*b)) N :=
    le_congr (congrAp2 powF (by unfold J stride; ipra_ring) (.eqRefl _)) (.eqRefl _) hA
  have wbound := RawCharacterRightStripTail.fraction_weight J K (succ b) b N hb (le_refl (succ b)) hJ
  have hLen : Γ ⊢[PRAAx] le (binaryLength N+two) ((stride k b+two)*succ r) := by
    have main := add_le_add₂ (binary_length_le_of_le_pow N _ hB) (le_refl two)
    exact le_trans main (le_of_eq_add (d := two*r) (by ipra_ring))
  have logBound : Γ ⊢[PRAAx] le L (C*unit (r*k)) := by
    have step := pw_le_pw k (RationalClosure.succ_le_two_pow (Γ := Γ) r)
    exact le_trans (pw_le_pw k hLen)
      (le_congr (pw_mul_bases (stride k b+two) (succ r) k).eqSymm
        (congrMul (.eqRefl _) (pw_pow two r k)) (mul_le_mul_left C step))
  have step := mul_le_mul_left ((N*unit r)*w) logBound
  have exp : Γ ⊢[PRAAx] unit r*unit (r*k) ≐ unit J :=
    (pw_add two r (r*k)).eqSymm.eqTrans (congrAp2 powF (by unfold J; ipra_ring) (.eqRefl _))
  have paid := le_congr (.eqRefl _)
    ((show Γ ⊢[PRAAx] ((N*unit r)*w)*(C*unit (r*k)) ≐ C*(N*(unit r*unit (r*k))*w) by ipra_ring).eqTrans
      (congrMul (.eqRefl _) (congrMul (congrMul (.eqRefl _) exp) (.eqRefl _))))
    step
  exact le_trans paid (mul_le_mul_left C wbound)

private theorem scaled_sum_le (f g : PTm 2) (A B N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift A*inst2 f (var 0) (Syn.shift x))
        (Syn.shift B*inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (A*ap2 (sumF f) N x) (B*ap2 (sumF g) N y) := by
  refine le_congr (.eqRefl _) (by ipra_ring)
    (sum_scaled_le_weighted_pair f g g A B zero x y y N (.allI (.impI ?_)))
  rw [show Syn.shift (zero : PTm n) = zero by simp [Syn.shift]]
  exact le_congr (.eqRefl _) (by ipra_ring) (.impE h.allOpen.wk Prf.hyp0)

private theorem offset_sum_le (g : PTm 2) (A D U x : PTm n)
    (h : Γ ⊢[PRAAx] le (A+D) U) :
    Γ ⊢[PRAAx] le (ap2 (sumF (offB g)) D (pairT A x)) (ap2 (sumF g) U x) := by
  have initial : Γ ⊢[PRAAx] le (ap2 (sumF (offB g)) D (pairT A x)) (ap2 (sumF g) (A+D) x) :=
    le_congr (.eqRefl _) (sum_split g A D x).eqSymm (le_add_left _ _)
  exact le_trans initial (SumReindex.sum_le_bound g h)

/-- A clipped geometric block of the actual weighted harmonic Mangoldt sum
is bounded by its rank-dependent dyadic payment. -/
theorem sampled_block_bound (data : Observation) (smoothing : SmoothingData)
    (r A D U x : PTm n)
    (hMesh : Γ ⊢[PRAAx] le one (scalarAt smoothing.mesh x))
    (hHorizon : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x * pw two (two*(two*U)))
      (scalarAt smoothing.horizon x))
    (hb : Γ ⊢[PRAAx] le one (pw (scalarAt data.grid.scale x) (num 3)))
    (hA : Γ ⊢[PRAAx] le (unit (r*stride (scalarAt data.order x)
      (pw (scalarAt data.grid.scale x) (num 3)))) A)
    (hD : Γ ⊢[PRAAx] le (A+D) (succ U))
    (hU : Γ ⊢[PRAAx] le U (unit (succ r*stride (scalarAt data.order x)
      (pw (scalarAt data.grid.scale x) (num 3))))) :
    let F := fact (scalarAt smoothing.horizon x)
    let K := scalarAt data.weightClock x
    let s := stride (scalarAt data.order x) (pw (scalarAt data.grid.scale x) (num 3))
    let B := pw (s+two) (scalarAt data.order x)
    let f := decayComponentBody true data smoothing
    Γ ⊢[PRAAx] le (unit r * ap2 (sumF (offB f)) D (pairT A x)) (num 8 * unit s * F * (B*unit K)) := by
  intro F K s B f
  let y := pairT (scalarAt smoothing.mesh x) F
  let c := unit (r*s)
  have hAU : Γ ⊢[PRAAx] le c A := hA
  have lower := unit_positive (Γ := Γ) (r*s)
  have blockCompare : Γ ⊢[PRAAx] le ((c*unit r)*ap2 (sumF (offB f)) D (pairT A x))
      ((two*(B*unit K))*ap2 (sumF (offB (LamB wt))) D (pairT A y)) := by
    refine scaled_sum_le _ _ _ _ D _ _ (.allI (.impI ?_))
    let i : PTm (n+1) := var 0
    let X := Syn.shift x
    let Z := Syn.shift A
    let Δ := lt i (Syn.shift D)::Γ.map Fm.shift
    let v := Z+i
    have vLo : Δ ⊢[PRAAx] le (Syn.shift c) v := le_trans (Order.shift_le hAU).wk (le_add_right Z i)
    have vLt : Δ ⊢[PRAAx] lt v (Syn.shift (succ U)) := by
      simp only [Syn.shift,PTm.subst_succ]
      have iv : Δ ⊢[PRAAx] le (succ i) (Syn.shift D) := Prf.hyp0
      exact le_trans (le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left Z iv))
        (by simpa only [Δ,i,Z,Syn.shift,PTm.subst_add,PTm.subst_succ] using (Order.shift_le hD).wk)
    have vHi : Δ ⊢[PRAAx] le v (Syn.shift U) :=
      Order.le_of_lt_succ (by simpa only [Syn.shift,PTm.subst_succ] using vLt)
    have hU' : Δ ⊢[PRAAx] le (Syn.shift U)
        (unit (succ (Syn.shift r)*stride (scalarAt data.order X)
          (pw (scalarAt data.grid.scale X) (num 3)))) := by
      simpa only [X,Syn.shift,subst_unit,PTm.subst_mul,PTm.subst_succ,RawCharacterFractionalLogWeight.subst_stride,
        subst_scalarAt,subst_ap2,PTm.subst_num] using (Order.shift_le hU).wk
    have en : Syn.shift (pairT A x) = pairT Z X := by simp only [Z,X,Syn.shift,subst_pairT]
    have ey : Syn.shift (pairT A y) = pairT Z (Syn.shift y) := by simp only [Z,Syn.shift,subst_pairT]
    rw [en,ey]
    refine le_congr (congrMul (.eqRefl _) (inst2_offB_pair f i Z X)).eqSymm
      (congrMul (.eqRefl _) (inst2_offB_pair (LamB wt) i Z (Syn.shift y))).eqSymm ?_
    rw [decay_component_at,inst2_LamB]
    let k := scalarAt data.order X
    let b := pw (scalarAt data.grid.scale X) (num 3)
    let p := scalarAt data.weightClock X
    let w := rootWeight p (succ b) b v
    let lr := pw (binaryLength v+two) k
    let T := twistedResidue (scalarAt smoothing.twist X) (scalarAt smoothing.modulus X) v
    let L := Lam wt v (Syn.shift y)
    have hB' : Δ ⊢[PRAAx] le one b := by
      simpa only [b,X,Syn.shift,subst_scalarAt,subst_ap2,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]
        using (Order.shift_one_le hb).wk
    have cRead : Syn.shift c = unit (Syn.shift r*stride k b) := by
      simp only [c,s,k,b,X,Syn.shift,subst_unit,PTm.subst_mul,RawCharacterFractionalLogWeight.subst_stride,
        subst_scalarAt,subst_ap2,PTm.subst_num]
    have row := sampled_row_bound p b k (Syn.shift r) v hB' (by rwa [cRead] at vLo) (le_trans vHi hU')
    have shiftY : Syn.shift y = pairT (scalarAt smoothing.mesh X) (fact (scalarAt smoothing.horizon X)) := by
      simp only [y,F,X,Syn.shift,subst_pairT,subst_scalarAt,fact,subst_ap2,PTm.subst_zero]
    simp only [Syn.shift,PTm.subst_mul,subst_unit,B,K,s,subst_ap2,subst_scalarAt,PTm.subst_num,
      RawCharacterFractionalLogWeight.subst_stride,PTm.subst_add,if_true,two,one,
      PTm.subst_succ,PTm.subst_zero]
    rw [← shiftY]
    change Δ ⊢[PRAAx] le ((Syn.shift c*unit (Syn.shift r))*(T*L*w*lr))
      ((two*(pw (stride k b+two) k*unit p))*L)
    have start : Δ ⊢[PRAAx] le ((Syn.shift c*unit (Syn.shift r))*w*lr)
        ((v*unit (Syn.shift r))*w*lr) :=
      mul_le_mul_right lr (mul_le_mul_right w (mul_le_mul_right _ vLo))
    have growth := Common.mul_le_mul (mul_le_mul_right L (twisted_residue_le_two (scalarAt smoothing.twist X) (scalarAt smoothing.modulus X) v))
      (le_trans start row)
    exact le_congr (by ipra_ring) (by ipra_ring) growth
  have sumMain := offset_sum_le (LamB wt) A D (succ U) y hD
  have cheb := psi_le hMesh hHorizon
  have upperR := mul_le_mul_left (two*(B*unit K)) (le_trans sumMain cheb)
  have rhs := mul_le_mul_left ((two*(B*unit K))*num 4*F) hU
  have exp : Γ ⊢[PRAAx] c*unit s ≐ unit (succ r*s) :=
    (pw_add two (r*s) s).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))
  refine mul_le_cancel_at (Common.pos_of_one_le lower) ?_
  refine le_trans (le_congr (by ipra_ring) (.eqRefl _) blockCompare) (le_trans upperR ?_)
  exact le_congr (by ipra_ring)
    ((congrMul (.eqRefl _) exp.eqSymm).eqTrans (by ipra_ring)) rhs

/-- The independent one-unit root rounding sum is finite and can be
paid by increasing the actual root clock. -/
theorem rounding_sum_bound (data : Observation) (smoothing : SmoothingData) (N x : PTm n)
    (hMesh : Γ ⊢[PRAAx] le one (scalarAt smoothing.mesh x))
    (hHorizon : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*pw two (two*(two*N)))
      (scalarAt smoothing.horizon x)) :
    let F := fact (scalarAt smoothing.horizon x)
    Γ ⊢[PRAAx] le (ap2 (sumF (decayComponentBody false data smoothing)) (succ N) x)
      (num 8*N*F*pw (binaryLength N+two) (scalarAt data.order x)) := by
  intro F
  let f := decayComponentBody false data smoothing
  let y := pairT (scalarAt smoothing.mesh x) F
  let C := pw (binaryLength N+two) (scalarAt data.order x)
  have compared : Γ ⊢[PRAAx] le (one*ap2 (sumF f) (succ N) x) ((two*C)*Psi wt N y) := by
    refine scaled_sum_le f (LamB wt) one (two*C) (succ N) x y (.allI (.impI ?_))
    let i : PTm (n+1) := var 0
    let X := Syn.shift x
    let J := Syn.shift N
    let Y := Syn.shift y
    let Δ := lt i (Syn.shift (succ N)) :: Γ.map Fm.shift
    have hj : Δ ⊢[PRAAx] lt i (succ J) := by
      simpa only [Δ,J,Syn.shift,PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift (succ N)))
    have hb : Δ ⊢[PRAAx] le i (unit (binaryLength J)) :=
      le_trans (Order.le_of_lt_succ hj) (GaussianRootSchedule.binary_length_correct J).andE₁
    have hLog := pw_le_pw (scalarAt data.order X)
      (add_le_add₂ (binary_length_le_of_le_pow i (binaryLength J) hb) (le_refl two))
    have hTwist := twisted_residue_le_two (Γ := Δ) (scalarAt smoothing.twist X)
      (scalarAt smoothing.modulus X) i
    have h := Common.mul_le_mul (mul_le_mul_right (Lam wt i Y) hTwist) hLog
    have yRead : Y = pairT (scalarAt smoothing.mesh X) (fact (scalarAt smoothing.horizon X)) := by
      simp only [Y,y,F,X,Syn.shift,subst_pairT,subst_scalarAt,fact,subst_ap2,PTm.subst_zero]
    rw [decay_component_at false data smoothing i X,inst2_LamB,← yRead]
    simp only [Bool.false_eq_true,if_false,Syn.shift,PTm.subst_mul,C,subst_ap2,subst_scalarAt,
      subst_binaryLength,PTm.subst_add,one,two,PTm.subst_succ,PTm.subst_zero]
    change Δ ⊢[PRAAx] le
      (one*(twistedResidue (scalarAt smoothing.twist X) (scalarAt smoothing.modulus X) i*
        Lam wt i Y*one*pw (binaryLength i+two) (scalarAt data.order X)))
      ((two*pw (binaryLength J+two) (scalarAt data.order X))*Lam wt i Y)
    exact le_congr (by ipra_ring) (by ipra_ring) h
  exact le_congr (one_mul _) (by ipra_ring)
    (le_trans compared (mul_le_mul_left (two*C) (psi_le hMesh hHorizon)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDecayErrorBound
