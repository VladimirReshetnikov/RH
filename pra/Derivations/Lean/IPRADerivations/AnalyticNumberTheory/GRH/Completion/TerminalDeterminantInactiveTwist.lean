import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantCombinedModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexNormTwistPlaces
import IPRADerivations.Core.SpecializeTactic

/-! # The signed valuation test for an inactive twist

The combined row cancels the two norm ratios at every prime. The
remaining credits are the index counted in each embedding on both
sides and, at the exceptional prime, the level allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (nonzero value value_power subst_nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open TerminalCorrectedGram (Data)
open TerminalIndexTable (row)
open TerminalOriginalPrimeExponent (SourceData)

variable {Γ : List (Fm PTm 1)} (s : SourceData) (P τ h r : PTm 1)
  (a : Data 1) (g v B : PTm 2)

namespace TerminalIndexNorm

open RationalValuationColumn (chargesAt totalAt)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEmbeddingCost (amount)
open TerminalGainPrice (at_variable)
open TerminalWeightedPair (atInput)

private theorem ratio_at (b p : PTm 1) (w : PTm 2) :
    inst2 (ratio (atInput a (var 1 : PTm 2)) (scalarAt b (var 1)) w) p (var 0) =
      ratio a b (inst2 w p (var 0)) := by
  simp only [inst2,ratio,RationalDivision.subst_divide,RationalMonicScalarNorm.subst_norm,
    Data.F,TerminalCrossScalar.subst_rows,atInput,subst_scalarAt,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero,at_variable]

/-- An exact identity before either the active or inactive test.
The power occurs once, on the valuation of the local determinant. -/
theorem combined_twist_value (p : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hn : Γ ⊢[PRAAx] nonzero (a.q r))
    (hg : Γ ⊢[PRAAx] nonzero (inst2 (gammaRatio a g) p (var 0)))
    (hv : Γ ⊢[PRAAx] nonzero (inst2 (volumeRatio a v) p (var 0))) :
    let y := (twist a (inst2 g p (var 0)) (inst2 v p (var 0))).q r
    let C := ((twistInput s P τ h a g v B).chart r).combined
    Γ ⊢[PRAAx] nonzero y ⋏ ZT.eq (C.val p (var 0) + value p (scalarPower (a.q r) P))
      (ZT.ofNat (two*a.degree*row s P (τ*h) p (var 0)) + ZT.ofNat P*value p y) := by
  intro y C
  have eg : inst2 (gammaRatio a g) p (var 0) = ratio a a.gamma (inst2 g p (var 0)) :=
    ratio_at a a.gamma p g
  have ev : inst2 (volumeRatio a v) p (var 0) = ratio a a.volume (inst2 v p (var 0)) :=
    ratio_at a a.volume p v
  rw [eg] at hg
  rw [ev] at hv
  have e := change a p r (inst2 g p (var 0)) (inst2 v p (var 0)) hp hm hn hg hv
  have col (w : PTm 2) := totalAt w P a.degree p (var 0) (Γ := Γ)
    (by rw [at_variable]; exact hm)
  have f := sum_at (Γ := Γ) s P (τ*h) a.degree (a.auxiliary r)
    (chargesAt (gammaRatio a g) P) (chargesAt (volumeRatio a v) P) p (var 0)
  have u := col (gammaRatio a g)
  have z := col (volumeRatio a v)
  simp only [at_variable] at f u z
  change Γ ⊢[PRAAx] ZT.eq (C.val p (var 0)) _ at f
  have eq := e.andE₂
  rw [← eg,← ev] at eq
  refine .andI e.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_add,ZT.toZ_eq f,ZT.toZ_eq (value_power p (a.q r) P hp hn).andE₂,
    ZT.toZ_mul,ZT.toZ_eq eq]
  simp only [amount,y,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_neg,
    ZT.toZ_eq u,ZT.toZ_eq z,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

#print axioms combined_twist_value

end TerminalIndexNorm

namespace TerminalDeterminantProduct

open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalSupMetric (denominatorOf)
open TerminalIndexNorm (twist twistInput gammaRatio volumeRatio combined_twist_value)
open TerminalOriginalPrimeLoss (smallNonsplit)

variable {M : PRAModel} {x : M.V}

theorem twist_ratios_at (N p : PTm 1)
    (live : Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
      nonzero (gammaRatio a g) ⋏ nonzero (volumeRatio a v)) ∈ theory M x)
    (hi : lt p N ∈ theory M x) (hp : prime p ∈ theory M x) :
    (nonzero (inst2 (gammaRatio a g) p (var 0)) ⋏
      nonzero (inst2 (volumeRatio a v) p (var 0))) ∈ theory M x := by
  ipra_derive [live,hi,hp]
  ipra_specialize live at p as t with [hi,hp] using [Fermat.subst_prime,subst_nonzero]
  have sub : Syn.inst p = ![p,var 0] := by funext i; fin_cases i <;> rfl
  simpa only [inst2,sub] using t

/-- The live condition is supplied by the same local field readings
as the signed pricing. Only primes singled out by `inactiveChecks`
require a local lower bound. -/
theorem inactive_of_twist (N : PTm 1) (hm : le one a.degree ∈ theory M x)
    (hn : nonzero (a.q r) ∈ theory M x)
    (live : Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
      nonzero (gammaRatio a g) ⋏ nonzero (volumeRatio a v)) ∈ theory M x) :
    let Q := scalarPower (a.q r) P
    let C := ((twistInput s P τ h a g v B).chart r).combined
    (∀ p : PTm 1, lt p N ∈ theory M x → prime p ∈ theory M x →
      (smallNonsplit s.twist p s.far ≐ zero) ∈ theory M x →
      let K := stackLevelCredit s (a.degree*P) r p
      let y := (twist a (inst2 g p (var 0)) (inst2 v p (var 0))).q r
      (dvd p (denominatorOf Q) ∈ theory M x ∨
        zle (ZT.ofNat zero) (C.val p (var 0)+ZT.ofNat K) ∉ theory M x) →
      nonzero y ∈ theory M x →
      zle (-(ZT.ofNat P*value p y))
        (ZT.ofNat (two*a.degree*row s P (τ*h) p (var 0))+ZT.ofNat K) ∈ theory M x) →
    inactiveChecks s Q (a.degree*P) r N C (theory M x) := by
  intro Q C bound
  unfold inactiveChecks
  intro p hi hp off credit bad
  have ratios := twist_ratios_at a g v N p live hi hp
  obtain ⟨nz,read⟩ := mem_and_iff.mp (ipra_fact [hp,hm,hn,ratios] =>
    combined_twist_value s P τ h r a g v B p hp hm hn ratios.andE₁ ratios.andE₂)
  ipra_derive [read,paid := bound p hi hp off bad nz]
  ipra_zle [Q,C,credit] zsl paid with ZT.toZ_eq read

#print axioms twist_ratios_at
#print axioms inactive_of_twist

end TerminalDeterminantProduct
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
