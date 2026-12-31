import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEnergy
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingHeights
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianGramCap
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalMonomialNonnegative

/-! # The bound on one group of column energies

Each group contributes a nonnegative rational monomial. Its degree is
the number of boxes in that group, and its factorial bound uses the
row lengths of those columns. The original matrix energy suffices even
when the diagonal entries come from a Jacobi representative. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Occupancy (initial)
open LeanProofs.IPRA.Combinatorics.FactorialMajorization (factorials)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingOccupancy (fits fullHeight fullHeight_at fits_group groupHeight groupBody
  groupData groupBody_at incidence prefixProduct subst_prefixProduct prefix_embed)
open GaussianJacobi (representative representative_total_le)
open GaussianMatrixEnergy (total subst_total)
open Products (fact)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteProduct (product product_well_formed)
open RationalGaussianEmbedding (axis axis_congr embed embed_axis scalarZero)
open RationalMonomialBound (powers monomial_nonnegative)
open RationalNormalForm (normalize_fixed_point)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSignedInteger (natCode)
open TerminalFillingDiagramRows (decodedFilling decoded_valid)
open TerminalFillingProductAction (dimension subst_dimension subst_height fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D E W d M N i j Q T : PTm n}

def groupSize (g : PTm 2) (D d y j : PTm n) :=
  ap2 (sumF (groupHeight g)) d (pairT j (pairT D y))

def groupFactorial (g : PTm 2) (D d N y j : PTm n) :=
  ap2 (prodF (factorials (oB (initial (groupHeight g))))) N (pairT d (pairT j (pairT D y)))

ipra_subst groupSize
ipra_subst groupFactorial

theorem full_fits (hn : Γ ⊢[PRAAx] dimensions D d N) : Γ ⊢[PRAAx] fits D d N fullHeight D := by
  unfold fits
  ipra_enter [hk] with [hn] using [subst_dimensions,subst_dimension,subst_entry,subst_height]
  rw [fullHeight_at]
  exact .andI (le_refl _) (dimension_le hn hk)

theorem group_energy_at (g : PTm 2) (D E W d N y P : PTm n) (hj : Γ ⊢[PRAAx] lt j M) :
    let m := dimension (entry E j)
    let x := pairT j (pairT D y)
    Γ ⊢[PRAAx] inst2 (groupBody g) j (groupData D (energyLists E W M N) P d y) ≐
      prefixProduct (groupHeight g) d (energyList (entry W j) m m N) x P := by
  dsimp only
  refine (groupBody_at _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [energyLists_at E W N hj] using [subst_prefixProduct]

theorem group_energy_embed (g : PTm 2) (W y : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hn : Γ ⊢[PRAAx] dimensions D d N)
    (_he : Γ ⊢[PRAAx] dimensions E M N) (_hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j M) :
    let P := decodedFilling D d i
    let m := dimension (entry E j)
    let z := pairT d (pairT (pairT j (pairT D y)) P)
    Γ ⊢[PRAAx] inst2 (groupBody g) j (groupData D (energyLists E W M N) P d y) ≐
      embed (product (powers energyRow (oB (incidence (groupHeight g)))) N
        (pairT (energyData (entry W j) m m) z)) := by
  dsimp only
  refine (group_energy_at _ _ _ _ _ _ _ _ hj).eqTrans (prefix_embed energyRow
    (decoded_valid _ _ _ hd) (fits_group _ _ _ (full_fits hn)) ?_)
  ipra_enter [hk] using [subst_energyList,subst_energyData,subst_entry,subst_dimension]
  exact energyList_at _ _ _ hk

theorem group_energy_axis (g : PTm 2) (W y : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hn : Γ ⊢[PRAAx] dimensions D d N)
    (he : Γ ⊢[PRAAx] dimensions E M N) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j M) :
    let P := decodedFilling D d i
    Γ ⊢[PRAAx] axis (inst2 (groupBody g) j (groupData D (energyLists E W M N) P d y)) :=
  axis_congr (group_energy_embed g W y hd hn he hi hj).eqSymm (embed_axis _)

theorem group_energy_nonnegative (g : PTm 2) (W y : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hn : Γ ⊢[PRAAx] dimensions D d N)
    (he : Γ ⊢[PRAAx] dimensions E M N) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j M) :
    let P := decodedFilling D d i
    Γ ⊢[PRAAx] rationalLE scalarZero
      (fstT (inst2 (groupBody g) j (groupData D (energyLists E W M N) P d y))) := by
  have e := group_energy_embed g W y hd hn he hi hj
  have read := e.fstE.eqTrans (normalize_fixed_point _ (product_well_formed _ _ _))
  exact rationalLE_congr (.eqRefl _) read.eqSymm
    (monomial_nonnegative _ _ _ _ _ (energyRow_nonnegative _ _ _ _))

theorem group_energy_le (g : PTm 2) (y : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hn : Γ ⊢[PRAAx] dimensions D d N)
    (he : Γ ⊢[PRAAx] dimensions E M N) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j M)
    (mass : let m := dimension (entry E j)
            Γ ⊢[PRAAx] rationalLE (total (entry W j) m m) T) :
    let P := decodedFilling D d i
    let u := inst2 (groupBody g) j (groupData D (energyLists E W M N) P d y)
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (fact (groupSize g D d y j))) (fstT u))
      (multiply (natCode (groupFactorial g D d N y j)) (power T (groupSize g D d y j))) := by
  dsimp only
  ipra_rw [group_energy_at g D E W d N y (decodedFilling D d i) hj]
    using [subst_rationalLE,subst_multiply]
  exact decoded_prefix_energy_le _ _ hd hi (fits_group _ _ _ (full_fits hn)) (dimension_le he hj) mass

theorem group_representative_energy_le (g : PTm 2) (y : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hn : Γ ⊢[PRAAx] dimensions D d N)
    (he : Γ ⊢[PRAAx] dimensions E M N) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j M) (hq : Γ ⊢[PRAAx] le one Q)
    (mass : let m := dimension (entry E j)
            Γ ⊢[PRAAx] rationalLE (total (entry W j) m m) T) :
    let P := decodedFilling D d i
    let u := inst2 (groupBody g) j (groupData D (energyLists E (representatives E W M Q) M N) P d y)
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (fact (groupSize g D d y j))) (fstT u))
      (multiply (natCode (groupFactorial g D d N y j)) (power T (groupSize g D d y j))) := by
  refine group_energy_le g y hd hn he hi hj ?_
  dsimp only
  ipra_rw [representatives_at E W Q hj] using [subst_rationalLE,subst_total]
  exact representative_total_le hq mass

#print axioms subst_groupSize
#print axioms subst_groupFactorial
#print axioms full_fits
#print axioms group_energy_at
#print axioms group_energy_embed
#print axioms group_energy_axis
#print axioms group_energy_nonnegative
#print axioms group_energy_le
#print axioms group_representative_energy_le

end LeanProofs.IPRA.Analysis.GaussianFillingAction
