import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWindow

/-! The two signed Jacobi rows at the origin coincide. Their common
Gaussian time is `c(2j+1)^2/(4d)` and their root phase comes from the
same odd square. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiOrigin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient_one remainder subst_remainder)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_neg)
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianEulerIntegrandName (decayF decayData subst_decayPoint)
open GaussianFourierMomentCommonGrid (weight)
open GaussianRationalHorner (qadd qmul subst_qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open TerminalVacuumJacobiIndex (mode stepIndex paired)
open TerminalVacuumJacobiSummand (wave halfIndex sample phaseIndex phaseOrder subst_phaseOrder)
open TerminalVacuumJacobiWindow (window body data body_at)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def odd (j : PTm n) := two*j+one
def time (c j : PTm n) := c*(odd j*odd j)
def timeDenominator (d : PTm n) := num 4*d
def spatial (q c d j : PTm n) := ap2 decayF q (decayData (time c j) (timeDenominator d))
def phase (p j : PTm n) :=
  let A := phaseOrder (one : PTm n)
  rootSample p A (remainder (ZT.ofNat (odd j*odd j)) A)

def term (p q c d j : PTm n) := qmul (spatial q c d j) (phase p j)
def normalizer (p q c d K : PTm n) := window p q one c d K (ZT.ofNat zero) (ZT.ofNat zero)

ipra_subst odd
ipra_subst time
ipra_subst timeDenominator
private theorem subst_decayData {m : ℕ} (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (decayData a b) = decayData (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [decayData,GaussianGammaFiniteApproximantName.exponentialInputData,
    GaussianRadiusExponentialName.subst_data,GaussianNameBounds.subst_U,subst_decayPoint]

ipra_subst spatial [subst_decayData]
ipra_subst phase [ZT.subst_ofNat]
ipra_subst term

private theorem wave_at_origin (back : Bool) (j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (wave one (ZT.ofNat zero) (mode back one (ZT.ofNat zero) j))
      (if back then -(ZT.ofNat (odd j)) else ZT.ofNat (odd j)) := by
  have read := ZT.toZ_eq (quotient_one (Γ := Γ) (ZT.ofNat (zero : PTm n)))
  apply ZT.derive
  cases back <;>
    simp only [wave,mode,stepIndex,halfIndex,odd,Bool.false_eq_true,if_false,if_true,
      ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_neg] at read ⊢ <;>
    ipra_simps <;>
    linear_combination -2*read

private theorem wave_abs (back : Bool) (j : PTm n) :
    Γ ⊢[PRAAx] zabs (wave one (ZT.ofNat zero) (mode back one (ZT.ofNat zero) j)) ≐ odd j := by
  have r := zabs_congr (ZT.toZ_eq (wave_at_origin (Γ := Γ) back j))
  cases back
  · exact r.eqTrans (zabs_ofNat _)
  · exact r.eqTrans ((zabs_neg _).eqTrans (zabs_ofNat _))

private theorem term_at_origin (back : Bool) (p q c d j : PTm n) :
    Γ ⊢[PRAAx] sample p q one c d (ZT.ofNat zero) (ZT.ofNat zero) (mode back one (ZT.ofNat zero) j) ≐
      term p q c d j := by
  let i := mode back one (ZT.ofNat zero) j
  let O := phaseOrder (one : PTm n)
  have gt : Γ ⊢[PRAAx] weight q (zabs (wave one (ZT.ofNat zero) i)) (two*one) c d ≐ spatial q c d j := by
    unfold spatial weight
    have er : Γ ⊢[PRAAx] decayData (c*(zabs (wave one (ZT.ofNat zero) i)*zabs (wave one (ZT.ofNat zero) i)))
        (d*((two*one)*(two*one))) ≐ decayData (time c j) (timeDenominator d) := by
      unfold time
      ipra_congr (decayData (var 0) (var 1) : PTm 2)
        with [congrMul (.eqRefl c) (congrMul (wave_abs back j) (wave_abs back j)),
          (by unfold timeDenominator; ipra_ring : Γ ⊢[PRAAx] d*((two*one)*(two*one)) ≐ timeDenominator d)]
        using [subst_decayData]
    exact congrAp2 decayF (.eqRefl q) er
  have same : Γ ⊢[PRAAx] ZT.eq (phaseIndex one (ZT.ofNat zero) (ZT.ofNat zero) i - ZT.ofNat (odd j*odd j))
      (ZT.ofNat O*ZT.ofNat zero) := by
    apply ZT.derive
    have e := ZT.toZ_eq (wave_at_origin (Γ := Γ) back j)
    simp only [i,phaseIndex,ZT.toZ_sub,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,e]
    cases back <;> simp only [Bool.false_eq_true,if_false,if_true,ZT.toZ_neg,ZT.toZ_ofNat] <;> ipra_simps <;> ring
  exact qmul_congr gt (phase_congr p O _ _ _ (TerminalVacuumJacobiSummand.order_positive one (le_refl one)) same)

/-- The literal normalizer has two equal terms for every unsigned row. -/
theorem original_row (p q c d j : PTm n) :
    Γ ⊢[PRAAx] inst2 body j (data p q one c d (ZT.ofNat zero) (ZT.ofNat zero)) ≐
      qadd (term p q c d j) (term p q c d j) :=
  (body_at p q one c d j _ _).eqTrans
    (qadd_congr (term_at_origin false p q c d j) (term_at_origin true p q c d j))

#print axioms original_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiOrigin
