import IPRADerivations.Algebra.FiniteSeries.CoordinateTensor
import IPRADerivations.Algebra.FiniteSeries.PackedMonicProjection
import IPRADerivations.Algebra.FiniteSeries.MonicRelations
import IPRADerivations.Algebra.FiniteSeries.RootPowers
import IPRADerivations.Algebra.FiniteAlgebra.CyclicTensor

/-! # The structure constants in the cyclic monic packet

Reduce powers of the generator before reading a digit. This identifies
the packed product with the natural cyclic tensor at every precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open MonicCoefficients
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot weighted_root_lt)
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (power_digit subst_digit)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord monic_product_table_at subst_monicPowerWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthSelectedDeterminant (residue_word_vector_at)
open TerminalFiniteAlgebraEmbedding (basisProductEntry subst_basisProductEntry)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients
open TerminalJetResidueProducts (equalResidueSlice)
open HeckeColengthResidueAlgebra (productVector)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem cyclic_packet_root (q m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] le two m) :
    let R := weightedRoot q one one
    Γ ⊢[PRAAx] coeffPower q m R zero (MonicBasis.basis q m one) m ≐ coeffUnit q m R zero := by
  intro R
  have pos := le_trans Common.one_le_two hm
  have rel := weighted_root_lt q one m one (le_trans Common.one_le_two hq) pos
  have norm := coeff_unit_one q m R zero hq pos rel
  exact (weighted_root_power q one m zero one hq hm).eqTrans
    ((scalar_right_congr q m one norm).eqTrans norm)

private theorem cyclic_multiply_basis (q m i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] le two m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] coeffMul q m (weightedRoot q one one) zero (MonicBasis.basis q m i) (MonicBasis.basis q m j) ≐
      MonicBasis.basis q m (rem (i+j) m) := by
  let R := weightedRoot q one one
  let Z := MonicBasis.basis q m one
  have pos := le_trans Common.one_le_two hm
  have rel := weighted_root_lt q one m one (le_trans Common.one_le_two hq) pos
  have root := cyclic_packet_root q m hq hm
  refine (mul_pair_congr q m R zero (generator_power q m R zero i hq hm rel hi).eqSymm
    (generator_power q m R zero j hq hm rel hj).eqSymm).eqTrans ?_
  refine (coeff_power_add q m R zero Z i j hq pos rel).eqSymm.eqTrans ?_
  exact (root_power_rem q m R zero Z m (i+j) root).eqTrans
    (generator_power q m R zero _ hq hm rel (rem_lt _ _ pos))

def cyclicPacketTable (q m : PTm n) :=
  let R := weightedRoot q one one
  productTable (pairT (pairT q m) zero) (monicProductWord q m R)
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients] in
ipra_subst cyclicPacketTable [subst_productTable,subst_pairT,subst_monicProductWord,subst_weightedRoot]

theorem cyclic_packet_entry (q m i j l : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] le two m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] basisProductEntry (cyclicPacketTable q m) i j l ≐
      basisProductEntry (cyclicTensor m) i j l := by
  let R := weightedRoot q one one
  let P := pairT (pairT q m) zero
  have pos := le_trans Common.one_le_two hm
  have h := le_trans Common.one_le_two hq
  have dims := fst_pair (Γ := Γ) (pairT q m) zero
  have eq : Γ ⊢[PRAAx] modulus P ≐ q := (congrFst dims).eqTrans (fst_pair q m)
  have em : Γ ⊢[PRAAx] width P ≐ m := (congrSnd dims).eqTrans (snd_pair q m)
  have e := monic_product_table_at P R i j l (le_congr (.eqRefl _) eq.eqSymm h)
    (le_congr (.eqRefl _) em.eqSymm pos) (lt_congr (.eqRefl _) em.eqSymm hi)
    (lt_congr (.eqRefl _) em.eqSymm hj) (lt_congr (.eqRefl _) em.eqSymm hl)
  dsimp only at e
  ipra_rw [eq,em] at e using [subst_basisProductEntry,subst_productTable,subst_monicProductWord,
    subst_digit,subst_monicPowerWord]
  have prod := (basis_product q m R zero i j hq pos (weighted_root_lt _ _ _ _ h pos) hi hj).eqSymm.eqTrans
    (cyclic_multiply_basis q m i j hq hm hi hj)
  refine e.eqTrans ((residue_word_vector_at q m _ l hl).eqSymm.eqTrans ?_)
  refine (entry_congr prod (.eqRefl _)).eqTrans ?_
  exact (residue_word_vector_at q m _ l hl).eqTrans ((power_digit q _ l hq).eqTrans
    (cyclic_tensor_at m i j l hi hj hl).eqSymm)

theorem cyclic_packet_slice (q m l : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] le two m) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] equalResidueSlice q m l (cyclicPacketTable q m) (cyclicTensor m) := by
  unfold equalResidueSlice
  ipra_enter [hi,hj] with [hq,hm,hl] using [subst_cyclicPacketTable,subst_cyclicTensor]
  exact congrAp2 remF (cyclic_packet_entry _ _ _ _ _ hq hm hi hj hl) (.eqRefl _)

variable [PackedMonicCoefficients]

private theorem cyclic_coordinate (q m A B l : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] le two m) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] entry (coeffMul q m (weightedRoot q one one) zero A B) l ≐
      entry (productVector q (cyclicTensor m) m A B) l := by
  let R := weightedRoot q one one
  let P := pairT (pairT q m) zero
  have dims := fst_pair (Γ := Γ) (pairT q m) zero
  have pos := le_trans Common.one_le_two hm
  have h := le_trans Common.one_le_two hq
  have rel := weighted_root_lt q one m one h pos
  have eq := monic_product_of_dimensions q m R P A B ((congrFst dims).eqTrans (fst_pair q m))
    ((congrSnd dims).eqTrans (snd_pair q m)) hq pos rel
  have prod := (PackedMonicCoefficients.read_product q m R zero A B hq pos rel).eqTrans eq.eqSymm
  refine (entry_congr prod (.eqRefl _)).eqTrans ?_
  exact product_vector_entry_of_slice _ _ _ _ _ _ _ h hl
    (cyclic_packet_slice _ _ _ hq hm hl)

theorem cyclic_tensor_model (q m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] tensorModel q m (weightedRoot q one one) zero (cyclicTensor m) := by
  unfold tensorModel tensorLeft tensorRow
  ipra_enter [hl] with [hq,hm] using [subst_weightedRoot,subst_cyclicTensor]
  exact cyclic_coordinate _ _ _ _ _ hq hm hl

theorem cleared_cyclic_product (p k c d m X Y A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hm : Γ ⊢[PRAAx] le two m)
    (hx : Γ ⊢[PRAAx] clearedTable p k c m X A) (hy : Γ ⊢[PRAAx] clearedTable p k d m Y B) :
    let q := pw p k
    Γ ⊢[PRAAx] clearedTable p k (c*d) m (rationalProduct (cyclicTensor m) m X Y)
      (coeffMul q m (weightedRoot q one one) zero A B) := by
  exact cleared_tensor_mul hp (cyclic_tensor_model _ _ hq hm) hx hy

#print axioms cyclic_tensor_model
#print axioms cyclic_packet_root
#print axioms cyclic_packet_entry
#print axioms cleared_cyclic_product

end LeanProofs.IPRA.Algebra.FiniteSeries
