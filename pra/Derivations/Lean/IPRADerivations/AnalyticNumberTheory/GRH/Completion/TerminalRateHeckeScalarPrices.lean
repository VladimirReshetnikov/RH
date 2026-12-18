import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeMultiplierPrices
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeScalarCharges

/-! # The level comparison from a single list of rational scalars

At each prime the data for the lift comparison consist of a coefficient
z and the scalars tᵢ. The required divisibility is by z^v ∏ tᵢ, and the
cyclic comparison is against the constant z. The correction hᵢ remains
common to all primes. Its charge is computed on tᵢ hᵢ directly. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArgmin (rationalEq)
open RationalDivision (divide reciprocal subst_reciprocal rationalEq_refl)
open RationalFinitePart (family)
open RationalGaussianEmbedding (scalarOne)
open RationalLiftCompression (Lift)
open RationalLogarithmRate (scalarFactors)
open RationalMonicConstant (constant subst_constant)
open RationalMonicFamilyProduct (comparison subst_comparison)
open RationalMonicLattice (lattice subst_lattice)
open RationalProductValues (regular)
open RationalWeightedLocal (coefficients subst_coefficients)
open SignedPrimeHeight (ScalarLevel)
open TerminalCorrectedGram (Data)

structure ScalarInputs where
  X : ScalarLevel
  L : Lift 2
  u : PTm 1
  F : CyclicSlots
  H : CyclicSlots

namespace ScalarInputs

variable {Γ : List (Fm PTm 1)} (d : ScalarInputs) (b : LocalField) (a : Data 1)
  (G V : PTm 2) (q p m N K : PTm 1)

def cyclic : CyclicInputs :=
  ⟨d.X.model,d.X.unit.model,d.X.comparison d.L d.u,zero,zero,d.F,d.H⟩

def prices : PriceInputs :=
  let r := d.X.rows d.cyclic.U (a.degree*b.power N)
  { d.cyclic.finiteInputs b a N K with charges := r, rows := r }

def levelTests :=
  let D := a.degree
  let n := b.size D
  let ref := constant (divide d.X.scalar scalarOne) n
  d.X.levels a.columnCount m N
    (b.reads D G V ⋏ coefficients (var 0) (reciprocal (divide (d.X.volume m) scalarOne)) b.volume n)
    (d.F.tests b D ref one q p ⋏ d.H.tests b D (b.A D) two q p)

def tests := regular d.L.factor m d.u ⋏ d.levelTests b a G V q p m N

private theorem lattice_of_eq {n : ℕ} {Δ : List (Fm PTm n)} {f : PTm 2}
    {ℓ F A B j k x t : PTm n} (e : Δ ⊢[PRAAx] A ≐ B)
    (h : Δ ⊢[PRAAx] lattice ℓ F (comparison f F (constant B j) j k x t) j) :
    Δ ⊢[PRAAx] lattice ℓ F (comparison f F (constant A j) j k x t) j := by
  ipra_rw [e] using [subst_lattice,subst_comparison,subst_constant]
  exact h

theorem tests_using (M : PTm 2)
    (e : ∀ {Δ : List (Fm PTm 3)}, Δ ⊢[PRAAx] rationalEq
      (inst2 d.L.factor (var 0) (Syn.shift (Syn.shift d.u)))
      (inst2 M (var 0) (Syn.shift (Syn.shift d.u))))
    (hv : Γ ⊢[PRAAx] le one a.columnCount)
    (h : Γ ⊢[PRAAx] d.levelTests b a G V q p m N) :
    Γ ⊢[PRAAx] d.cyclic.tests b a G V q p m N (d.X.directRows M d.u (a.degree*b.power N)) := by
  apply d.X.charged_using d.cyclic.U M (a.degree*b.power N) e hv
  unfold ScalarLevel.levels
  ipra_enter [hi,hp] with [hv]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨req,read,slots⟩
  have hd := le_congr (.eqRefl _) req.andE₁.eqSymm hv
  refine .andI req (.andI (.andI read.andE₁ ?_) (.andI ?_ slots.andE₂))
  · dsimp only [MonicInputs.volumeTest,CyclicInputs.monic,cyclic]
    ipra_rw [d.X.volume_ratio m hd] using [subst_coefficients,subst_reciprocal]
    exact read.andE₂
  · dsimp only [cyclic,CyclicSlots.tests]
    have u := slots.andE₁
    refine .andI u.andE₁ (.andI u.andE₂.andE₁ (.andI u.andE₂.andE₂.andE₁ ?_))
    exact lattice_of_eq (d.X.scalar_ratio m) u.andE₂.andE₂.andE₂

theorem tests_scalar (hv : Γ ⊢[PRAAx] le one a.columnCount)
    (h : Γ ⊢[PRAAx] d.tests b a G V q p m N) :
    Γ ⊢[PRAAx] d.cyclic.tests b a G V q p m N (d.prices b a N K).rows :=
  d.tests_using b a G V q p m N d.L.factor (rationalEq_refl _) hv h.andE₂

theorem log_scalar (hd : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] scalarFactors (family d.L.factor) (d.prices b a N K).cost m (pairT N d.u) K (var 0) :=
  d.cyclic.log_finite b a m N K hd

#print axioms tests_using
#print axioms tests_scalar
#print axioms log_scalar

end ScalarInputs
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
