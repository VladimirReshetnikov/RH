import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingDiagonalOrder
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGroupEnergy
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRealProductBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalFactorialProduct

/-! # A product of energy bounds for grouped filling columns

A group of size e contributes at most F T^e / e!, where F is the
product of row factorials and T bounds the total energy of its matrix.
The same bound works for every Jacobi precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.PairedSum (fstB sndB inst2_fstB inst2_sndB)
open GaussianFillingOccupancy (subst_groupData)
open GaussianJacobi (potential_bound representative_total_le)
open GaussianMatrixEnergy (total subst_total)
open GaussianRationalFiniteProduct (subst_realCap realCap_product subst_qprod)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive)
open RationalFactorialProduct (weight subst_weight terms terms_at weight_nonnegative le_weight_of_mul_le)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteProduct (product subst_product product_zero product_succ)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalOrderLaws (positive_nonneg product_nonneg)
open RationalRepresentationOrder (scalar_one_positive)
open TerminalFillingDiagramRows (subst_decodedFilling)
open TerminalFillingProductAction (dimension subst_dimension fillingValid subst_fillingValid
  subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D E W d M N i j Q y z : PTm n} {g b : PTm 2}

def energyTotals (b : PTm 2) (E W M z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    let m := dimension (entry (Syn.shift E) (var 0))
    rationalLE (total (entry (Syn.shift W) (var 0)) m m) (inst2 b (var 0) (Syn.shift z)))

ipra_subst energyTotals [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_total,
  subst_dimension,subst_entry,subst_inst2]

theorem energyTotals_at (h : Γ ⊢[PRAAx] energyTotals b E W M z) (hj : Γ ⊢[PRAAx] lt j M) :
    let m := dimension (entry E j)
    Γ ⊢[PRAAx] rationalLE (total (entry W j) m m) (inst2 b j z) := by
  dsimp only
  ipra_elim h at j with [hj] using [energyTotals,subst_rationalLE,subst_total,subst_dimension,
    subst_entry,subst_inst2]

def groupParameters (D d N y : PTm n) := pairT (pairT D d) (pairT N y)

def groupSizes (g : PTm 2) : PTm 2 :=
  let p := fstT (var 1)
  groupSize g (fstT p) (sndT p) (sndT (sndT (var 1))) (var 0)

def groupFactorials (g : PTm 2) : PTm 2 :=
  let p := fstT (var 1)
  let q := sndT (var 1)
  groupFactorial g (fstT p) (sndT p) (fstT q) (sndT q) (var 0)

def energyWeights (g b : PTm 2) : PTm 2 :=
  terms (fstB (groupFactorials g)) (sndB b) (fstB (groupSizes g))

def energyProduct (g b : PTm 2) (D d N M y z : PTm n) :=
  product (energyWeights g b) M (pairT (groupParameters D d N y) z)

ipra_subst groupParameters
ipra_subst energyProduct [subst_product,subst_groupParameters]

theorem groupSizes_at (g : PTm 2) (j D d N y : PTm n) :
    Γ ⊢[PRAAx] inst2 (groupSizes g) j (groupParameters D d N y) ≐ groupSize g D d y j := by
  unfold groupParameters
  ipra_eval [groupSizes,subst_groupSize]

theorem groupFactorials_at (g : PTm 2) (j D d N y : PTm n) :
    Γ ⊢[PRAAx] inst2 (groupFactorials g) j (groupParameters D d N y) ≐
      groupFactorial g D d N y j := by
  unfold groupParameters
  ipra_eval [groupFactorials,subst_groupFactorial]

theorem energyWeights_at (g b : PTm 2) (j D d N y z : PTm n) :
    Γ ⊢[PRAAx] inst2 (energyWeights g b) j (pairT (groupParameters D d N y) z) ≐
      weight (groupFactorial g D d N y j) (inst2 b j z) (groupSize g D d y j) := by
  rw [energyWeights,terms_at,inst2_fstB,inst2_sndB,inst2_fstB]
  ipra_rw [fst_pair,snd_pair,groupFactorials_at g j D d N y,groupSizes_at g j D d N y]
    using [subst_weight,subst_inst2]

theorem energyRows (p : PTm n) (mass : Γ ⊢[PRAAx] energyTotals b E W M z) :
    Γ ⊢[PRAAx] nonnegativeRows (sndB b) M (pairT p z) := by
  unfold nonnegativeRows
  ipra_enter [hj] with [mass] using [subst_energyTotals,subst_rationalLE,subst_scalarZero,subst_inst2]
  rw [inst2_sndB]
  ipra_rw [snd_pair] using [subst_rationalLE,subst_inst2]
  exact transitive (potential_bound _ _ _).andE₁ (energyTotals_at mass hj)

theorem energyProduct_nonnegative (g : PTm 2) (D d N y : PTm n)
    (mass : Γ ⊢[PRAAx] energyTotals b E W M z) :
    Γ ⊢[PRAAx] rationalLE scalarZero (energyProduct g b D d N M y z) := by
  unfold energyProduct
  ipra_induct_upto M using [subst_rationalLE,subst_scalarZero,subst_product]
  · exact rationalLE_congr (.eqRefl _) (product_zero _ _).eqSymm (positive_nonneg scalar_one_positive)
  · ipra_step [ih,hj] with [mass] using [subst_rationalLE,subst_scalarZero,subst_product,
      subst_energyTotals,subst_groupParameters]
    refine rationalLE_congr (.eqRefl _) (product_succ _ _ _).eqSymm (product_nonneg ih ?_)
    exact rationalLE_congr (.eqRefl _) (energyWeights_at _ _ _ _ _ _ _ _).eqSymm
      (weight_nonnegative _ _ (transitive (potential_bound _ _ _).andE₁ (energyTotals_at mass hj)))

theorem groupedUpper_energy (g : PTm 2) (y : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hn : Γ ⊢[PRAAx] dimensions D d N)
    (he : Γ ⊢[PRAAx] dimensions E M N) (mass : Γ ⊢[PRAAx] energyTotals b E W M z) :
    Γ ⊢[PRAAx] groupedUpper g D (energyLists E W M N) d M y (energyProduct g b D d N M y z) := by
  unfold groupedUpper energyProduct
  ipra_enter [hi] with [hd,hn,he,mass] using [subst_fillingValid,subst_dimensions,subst_energyTotals,
    subst_retainedFillingCount,subst_rationalLE,subst_fstT,subst_qprod,subst_groupData,
    subst_decodedFilling,subst_energyLists,subst_product,subst_groupParameters]
  refine (realCap_product _ _ _ _ _ ?_).andE₂.andE₂
  ipra_enter [hj] with [hd,hn,he,mass,hi] using [subst_fillingValid,subst_dimensions,subst_energyTotals,
    subst_retainedFillingCount,subst_realCap,subst_inst2,subst_groupData,subst_decodedFilling,
    subst_energyLists,subst_groupParameters]
  exact .andI (group_energy_axis _ _ _ hd hn he hi hj)
    (.andI (group_energy_nonnegative _ _ _ hd hn he hi hj)
      (rationalLE_congr (.eqRefl _) (energyWeights_at _ _ _ _ _ _ _ _).eqSymm
        (le_weight_of_mul_le (group_energy_le _ _ hd hn he hi hj (energyTotals_at mass hj)))))

theorem groupedUpper_representatives (g : PTm 2) (y : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hn : Γ ⊢[PRAAx] dimensions D d N)
    (he : Γ ⊢[PRAAx] dimensions E M N) (hq : Γ ⊢[PRAAx] le one Q)
    (mass : Γ ⊢[PRAAx] energyTotals b E W M z) :
    Γ ⊢[PRAAx] groupedUpper g D (energyLists E (representatives E W M Q) M N) d M y
      (energyProduct g b D d N M y z) := by
  refine groupedUpper_energy g y hd hn he ?_
  unfold energyTotals
  ipra_enter [hj] with [hq,mass] using [subst_energyTotals,subst_rationalLE,subst_total,
    subst_entry,subst_dimension,subst_representatives,subst_inst2]
  ipra_scope j sh Δ shifting [E,W,Q]
  ipra_rw [representatives_at E' W' Q' hj] using [subst_rationalLE,subst_total]
  exact representative_total_le hq (energyTotals_at mass hj)

#print axioms subst_energyTotals
#print axioms energyTotals_at
#print axioms subst_groupParameters
#print axioms subst_energyProduct
#print axioms groupSizes_at
#print axioms groupFactorials_at
#print axioms energyWeights_at
#print axioms energyRows
#print axioms energyProduct_nonnegative
#print axioms groupedUpper_energy
#print axioms groupedUpper_representatives

end LeanProofs.IPRA.Analysis.GaussianFillingAction
