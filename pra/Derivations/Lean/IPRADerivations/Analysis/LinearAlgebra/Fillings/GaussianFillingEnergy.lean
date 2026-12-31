import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingJacobi
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPrefixBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroPadding

/-! # Diagonal entries of Gram matrices for increasing fillings

The entries are squared column lengths. Appending zeroes to a common
length lets the occupancy estimate use a single row bound for all
groups, including groups of different dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open LeanProofs.IPRA.Combinatorics.Occupancy (initial)
open LeanProofs.IPRA.Combinatorics.FactorialMajorization (factorials)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open GaussianFillingOccupancy (assigned subst_assigned assigned_at fits decoded_prefix_real_le
  prefixProduct)
open GaussianJacobi (column_nonneg gram_diagonal)
open GaussianMatrixEnergy (column columnBody total column_at)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qzero)
open GaussianRationalLagrangeCardinals (delta_unequal)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_congr)
open GaussianScalarListedDiagonal (diagonal_at cell_at)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open Products (fact)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalArithmetic (multiply select_zero select_one)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteSum (sum sum_well_formed)
open RationalGaussianEmbedding (embed embed_canonical embed_congr subst_embed embed_axis
  canonical_axis_roundtrip)
open RationalNormalForm (normalize_fixed_point)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSignedInteger (natCode)
open RationalSumPadding (paddedBody padded_body_at padded_body_sum)
open SpreadOrthogonalProjector (gram)
open TerminalFillingDiagramRows (decodedFilling)
open TerminalFillingProductAction (dimension subst_dimension fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D A E W d M y k i j m r N x : PTm n} {g h : PTm 2}

def energyRow : PTm 2 := paddedBody columnBody

def energyData (T m r : PTm n) := pairT r (pairT T m)

ipra_subst energyData

theorem energyRow_at (T m : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] inst2 energyRow i (energyData T m r) ≐ column T m i :=
  ipra_chain [padded_body_at columnBody i r (pairT T m),select_one _ _ _ (sg_lt hi),column_at _ _ _]

theorem energyRow_nonnegative (T m r N : PTm n) :
    Γ ⊢[PRAAx] nonnegativeRows energyRow N (energyData T m r) := by
  unfold nonnegativeRows RationalConvexSecants.nonnegative
  ipra_enter [_hi] using [subst_energyData]
  ipra_scope i sh Δ shifting [T,m,r]
  have e := padded_body_at (Γ := Δ) columnBody i r' (pairT T' m')
  ipra_cases lt_or_le i r' as [inside,outside] with [e]
  · exact rationalLE_congr (.eqRefl _) (energyRow_at T' m' inside).eqSymm (column_nonneg _ _ _)
  · exact rationalLE_congr (.eqRefl _) (e.eqTrans (select_zero _ _ _ (sg_le outside))).eqSymm
      (reflexive _)

theorem energyRow_sum (T m : PTm n) (hr : Γ ⊢[PRAAx] le r N) :
    Γ ⊢[PRAAx] sum energyRow N (energyData T m r) ≐ total T m r :=
  padded_body_sum _ _ _ _ hr

private def energyBody : PTm 2 := embed (inst2 energyRow (var 0) (var 1))

def energyList (T m r N : PTm n) := sequence energyBody N (energyData T m r)

ipra_subst energyList

theorem energyList_at (T m r : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (energyList T m r N) i ≐ embed (inst2 energyRow i (energyData T m r)) := by
  ipra_seq hi [energyBody,subst_embed,subst_inst2]
  simp only [energyRow,paddedBody,columnBody,inst2,RationalSumPadding.subst_keepPath,
    GaussianMatrixEnergy.subst_column,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

theorem energyList_diagonal (T m : PTm n) (hr : Γ ⊢[PRAAx] le r N) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (energyList T m r N) i ≐ cell (gram T m r) i i :=
  ipra_chain [energyList_at _ _ _ (lt_of_lt_of_le hi hr),embed_congr (energyRow_at _ _ hi),
    congrPairT (normalize_fixed_point _ (sum_well_formed _ _ _)) (.eqRefl _),
    ← gram_diagonal T m hi]

theorem energyList_real (T m r : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    let a := entry (energyList T m r N) i
    Γ ⊢[PRAAx] a ≐ embed (fstT a) := by
  dsimp only
  ipra_rw [energyList_at T m r hi] using [subst_embed]
  exact (canonical_axis_roundtrip _ (embed_canonical _) (embed_axis _)).eqSymm

theorem energy_diagonal_at (T m : PTm n) (hr : Γ ⊢[PRAAx] le r N) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] cell (GaussianScalarListedDiagonal.diagonal (energyList T m r N) r) i i ≐
      cell (gram T m r) i i := by
  refine (diagonal_at _ _ _ hi).eqTrans ?_
  have e := energyList_at T m r (lt_of_lt_of_le hi hr)
  exact ipra_chain [recode_congr e, recode_eq _ (embed_canonical _), ← e, energyList_diagonal _ _ hr hi]

theorem energy_off_diagonal (T m N : PTm n) (hi : Γ ⊢[PRAAx] lt i r)
    (hj : Γ ⊢[PRAAx] lt j r) (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (GaussianScalarListedDiagonal.diagonal (energyList T m r N) r) i j ≐ qzero :=
  ipra_chain [cell_at _ _ _ _ hi hj, qmul_congr (delta_unequal _ _ ne) (.eqRefl _), qmul_zero_left _]

private def energies : PTm 2 :=
  let m := dimension (entry (fstT (var 1)) (var 0))
  let T := entry (fstT (sndT (var 1))) (var 0)
  energyList T m m (sndT (sndT (var 1)))

def energyLists (D A d N : PTm n) := sequence energies d (pairT D (pairT A N))

ipra_subst energyLists

theorem energyLists_at (D A N : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    let m := dimension (entry D k)
    Γ ⊢[PRAAx] entry (energyLists D A d N) k ≐ energyList (entry A k) m m N := by
  dsimp only
  ipra_seq hk [energies,subst_energyList,subst_dimension,subst_entry]

theorem assigned_energyLists (N : PTm n) (a : Γ ⊢[PRAAx] assigned g d M y A W)
    (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    Γ ⊢[PRAAx] assigned g d M y (energyLists D A d N) (energyLists E W M N) := by
  unfold assigned
  ipra_enter [hk] with [a,h] using [subst_assigned,subst_assignedDimensions,subst_energyLists]
  ipra_scope k sh Δ shifting [D,E,A,W,N]
  have v := assigned_at a hk
  refine .andI v.andE₁ ?_
  ipra_rw [energyLists_at D' A' N' hk,energyLists_at E' W' N' v.andE₁,
    v.andE₂,assigned_dimension_at h hk] using [subst_energyList]

theorem decoded_prefix_energy_le (V T : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (schedule : Γ ⊢[PRAAx] fits D d N h x)
    (hr : Γ ⊢[PRAAx] le r N) (mass : Γ ⊢[PRAAx] rationalLE (total V m r) T) :
    let E := ap2 (sumF h) d x
    let F := ap2 (prodF (factorials (oB (initial h)))) N (pairT d x)
    let w := prefixProduct h d (energyList V m r N) x (decodedFilling D d i)
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (fact E)) (fstT w)) (multiply (natCode F) (power T E)) := by
  refine decoded_prefix_real_le energyRow T hd hi schedule ?_ (energyRow_nonnegative V m r N)
    (rationalLE_congr (energyRow_sum V m hr).eqSymm (.eqRefl _) mass)
  ipra_enter [hj] using [subst_energyList,subst_energyData]
  exact energyList_at _ _ _ hj

#print axioms subst_energyData
#print axioms energyRow_at
#print axioms energyRow_nonnegative
#print axioms energyRow_sum
#print axioms subst_energyList
#print axioms energyList_at
#print axioms energyList_diagonal
#print axioms energyList_real
#print axioms energy_diagonal_at
#print axioms energy_off_diagonal
#print axioms subst_energyLists
#print axioms energyLists_at
#print axioms assigned_energyLists
#print axioms decoded_prefix_energy_le

end LeanProofs.IPRA.Analysis.GaussianFillingAction
