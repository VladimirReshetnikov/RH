import IPRADerivations.Algebra.FiniteSeries.CyclicPoint
import IPRADerivations.Algebra.FiniteSeries.MonicMatrixProjection
import IPRADerivations.Algebra.FiniteSeries.FourierSpecialize
import IPRADerivations.Algebra.FiniteSeries.DilationDescent
import IPRADerivations.Algebra.FiniteSeries.PackedTrace
import IPRADerivations.Algebra.FiniteSeries.ScalarCoordinates

/-! # A common polynomial for the powers of all rows of a Fourier copy

Compute the form once at row one over the cyclic packet.
Evaluation at Z^h gives the matching row h in the target packet.
This holds for every power and every word address. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients MonicCoefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot weighted_root_lt)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def copyPower (q F R S Z d L t m K a w h c j : PTm n) :=
  let P := copyMatrix q F t m w (fourierTable q F R S t m Z K a)
  jetPower q F R S (wordLength d L) (networkForm q F R S d L P (w*h+c)) j
omit [Coefficients] in
ipra_subst copyPower [subst_copyMatrix,subst_fourierTable,subst_jetPower,subst_wordLength,subst_networkForm]

def cyclicPower (q d L t m K a w c j : PTm n) :=
  copyPower q m (weightedRoot q one one) zero (basis q m one) d L t m K a w one c j
omit [Coefficients] in
ipra_subst cyclicPower [subst_copyPower,subst_weightedRoot,subst_basis]

theorem cyclic_fourier [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
    (q F R S Z d L t m K a w h c j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hh : Γ ⊢[PRAAx] lt h m) (hc : Γ ⊢[PRAAx] lt c w)
    (root : Γ ⊢[PRAAx] coeffPower q F R S Z m ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] jetMap packedEvalBody (wordLength d L) (cyclicPoint q F R S Z m h)
      (cyclicPower q d L t m K a w c j) ≐ copyPower q F R S Z d L t m K a w h c j := by
  have pos := le_trans Common.one_le_two hq
  have base := le_trans Common.one_le_two hm
  have bound := weighted_root_lt q one m one pos base
  have hom := cyclic_hom q F R S Z m h hq hF hR hm root
  have img := cyclic_generator q F R S Z m h hq hF hR hm
  have scal := hom_nat_scale_at packedEvalBody q m q F (cyclicPoint q F R S Z m h) a
    (monic_eval_scales _ _ _ _ _ _ pos)
  refine (jet_map_power packedEvalBody _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine jet_power_congr _ _ _ _ _ ?_ (.eqRefl _)
  refine map_network_rows packedEvalBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hq base bound hF hR hom ?_
  ipra_enter [hu] with [hq,hF,hR,hom,scal,img,hm,hh,hc,hL] using
    [subst_entry,subst_copyMatrix,subst_fourierTable,subst_cyclicPoint,subst_coeffHom,subst_homScale,
     subst_inst2,subst_coeffPower,subst_weightedRoot,subst_basis,pw]
  exact specialize_fourier_copy packedEvalBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hq hF hR hom scal img hm hh hc (le_trans hu hL)

#print axioms cyclic_fourier

theorem cyclic_trace [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
    (f : PTm 2) (q F R S Z d L t m K a w c j i x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hc : Γ ⊢[PRAAx] lt c w) (hi : Γ ⊢[PRAAx] lt i (wordLength d L))
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift x) ≐
        entry (copyPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift Z)
          (Syn.shift d) (Syn.shift L) (Syn.shift t) (Syn.shift m) (Syn.shift K) (Syn.shift a)
          (Syn.shift w) (var 0) (Syn.shift c) (Syn.shift j)) (Syn.shift i))) :
    let A := entry (cyclicPower q d L t m K a w c j) i
    Γ ⊢[PRAAx] coeffSum f q F m x ≐
      coeffScale q F (entry A zero * m) (coeffUnit q F R S) := by
  intro A
  refine monic_trace f _ _ _ _ _ _ A _ hq hF hR (le_trans Common.one_le_two hm) hz ?_
  unfold A
  ipra_enter [hh] with [hq,hF,hR,hm,hL,hc,hi,hz] using
    [subst_cyclicPower,subst_entry,subst_wordLength,subst_separatedPowers,pw]
  ipra_scope h sh Δ shifting [q,F,R,S,Z,d,L,t,m,K,a,w,c,j]
  have eq := cyclic_fourier q' F' R' S' Z' d' L' t' m' K' a' w' h c' j'
    hq hF hR hm hL hh hc hz.andE₁
  refine (rows.allOpen.wk.impE hh).eqTrans ?_
  exact (entry_congr eq.eqSymm (.eqRefl _)).eqTrans (jet_map_at _ _ _ _ _ hi)

#print axioms cyclic_trace

def copiedPowers (f : PTm 2) (q F R S Z d L t m K a w c j x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    inst2 f (var 0) (Syn.shift x) ≐
      copyPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift Z)
        (Syn.shift d) (Syn.shift L) (Syn.shift t) (Syn.shift m) (Syn.shift K) (Syn.shift a)
        (Syn.shift w) (var 0) (Syn.shift c) (Syn.shift j))
omit [Coefficients] in
ipra_subst copiedPowers [Syn.subst_shift,Syn.shift_subst,subst_copyPower,subst_inst2]

def tracedPower (q D B T d L t m K a w c j : PTm n) :=
  initialCoordinates q D B T (wordLength d L) m (cyclicPower q d L t m K a w c j)
omit [Coefficients] in
ipra_subst tracedPower [subst_initialCoordinates,subst_wordLength,subst_cyclicPower]

private theorem copied_slice (f : PTm 2) (q F R S Z d L t m K a w c j x i : PTm n)
    (rows : Γ ⊢[PRAAx] copiedPowers f q F R S Z d L t m K a w c j x) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 (jetSlice f) (var 0) (Syn.shift (pairT i x)) ≐
        entry (copyPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift Z)
          (Syn.shift d) (Syn.shift L) (Syn.shift t) (Syn.shift m) (Syn.shift K) (Syn.shift a)
          (Syn.shift w) (var 0) (Syn.shift c) (Syn.shift j)) (Syn.shift i)) := by
  ipra_enter [hh] using [subst_pairT]
  exact (jet_slice_at _ _ _ _).eqTrans (entry_congr (rows.allOpen.wk.impE hh) (.eqRefl _))

theorem cyclic_sum [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
    (f : PTm 2) (q F R S Z d L t m K a w c j x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hc : Γ ⊢[PRAAx] lt c w) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (rows : Γ ⊢[PRAAx] copiedPowers f q F R S Z d L t m K a w c j x) :
    Γ ⊢[PRAAx] jetSum f q F (wordLength d L) m x ≐ tracedPower q F R S d L t m K a w c j := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR,hm,hL,hc,hz,rows] using
    [subst_copiedPowers,subst_tracedPower,subst_jetSum,subst_wordLength,subst_separatedPowers,pw]
  ipra_scope i sh Δ shifting [q,F,R,S,Z,d,L,t,m,K,a,w,c,j,x]
  refine (jet_sum_at f _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (initial_coordinate _ _ _ _ _ _ _ _ hi).eqSymm)
  refine cyclic_trace (jetSlice f) q' F' R' S' Z' d' L' t' m' K' a' w' c' j' i (pairT i x')
    hq hF hR hm hL hc hi hz ?_
  exact copied_slice f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rows

theorem cyclic_descent [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
    (g f : PTm 2) (q D B T F R S Z d L t m K a w c j y x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hc : Γ ⊢[PRAAx] lt c w) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (hom : Γ ⊢[PRAAx] coeffHom g q D B T q F R S y)
    (sca : Γ ⊢[PRAAx] homNatScale g q D q F y)
    (rows : Γ ⊢[PRAAx] copiedPowers f q F R S Z d L t m K a w c j x) :
    Γ ⊢[PRAAx] jetMap g (wordLength d L) y (tracedPower q D B T d L t m K a w c j) ≐
      jetSum f q F (wordLength d L) m x :=
  (map_initial_coordinates g _ _ _ _ _ _ _ _ _ _ _ _ hom sca).eqTrans
    (cyclic_sum f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hm hL hc hz rows).eqSymm

#print axioms cyclic_sum
#print axioms cyclic_descent

end LeanProofs.IPRA.Algebra.FiniteSeries
