import IPRADerivations.Algebra.FiniteSeries.Convolution

/-! # Addresses and coefficients on the Cartesian product of occurrence lists -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- k is the number of occurrences in the second list. -/
def pairData (q F R S k x y : PTm n) := crossData q F R S x y k
omit [Coefficients] in
ipra_subst pairData [subst_crossData]

def pairAddress (a b : PTm 2) : PTm 2 :=
  let c := fstT (sndT (var 1))
  let k := sndT (sndT (var 1))
  inst2 a (quo (var 0) k) (fstT c) + inst2 b (rem (var 0) k) (sndT c)

def pairCoeff (c d : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let z := fstT (sndT (var 1))
  let k := sndT (sndT (var 1))
  coeffMul (fstT a) (sndT a) (fstT b) (sndT b)
    (inst2 c (quo (var 0) k) (fstT z)) (inst2 d (rem (var 0) k) (sndT z))

omit [Coefficients] in
theorem pair_address_at (a b : PTm 2) (q F R S k x y t : PTm n) :
    Γ ⊢[PRAAx] inst2 (pairAddress a b) t (pairData q F R S k x y) ≐
      inst2 a (quo t k) x + inst2 b (rem t k) y := by
  ipra_eval [pairAddress,pairData,crossData,subst_inst2,quo,rem]
  have data := snd_pair (Γ := Γ) (pairT (pairT q F) (pairT R S)) (pairT (pairT x y) k)
  exact congrAdd (congrInst2 a (congrAp2 quoF (.eqRefl t) data.sndE) data.fstE.fstE)
    (congrInst2 b (congrAp2 remF (.eqRefl t) data.sndE) data.fstE.sndE)

theorem pair_coeff_at (c d : PTm 2) (q F R S k x y t : PTm n) :
    Γ ⊢[PRAAx] inst2 (pairCoeff c d) t (pairData q F R S k x y) ≐
      coeffMul q F R S (inst2 c (quo t k) x) (inst2 d (rem t k) y) := by
  ipra_eval [pairCoeff,pairData,crossData,subst_coeffMul,subst_inst2,quo,rem]
  have data := snd_pair (Γ := Γ) (pairT (pairT q F) (pairT R S)) (pairT (pairT x y) k)
  exact mul_pair_congr _ _ _ _ (congrInst2 c (congrAp2 quoF (.eqRefl t) data.sndE) data.fstE.fstE)
    (congrInst2 d (congrAp2 remF (.eqRefl t) data.sndE) data.fstE.sndE)

omit [Coefficients] in
private theorem pair_decode (i j k : PTm n) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] (quo (i*k+j) k ≐ i) ⋏ (rem (i*k+j) k ≐ j) := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj)
  exact div_mod_unique_at pos (congrAdd (mul_comm i k) (.eqRefl j)) hj

omit [Coefficients] in
theorem pair_address_block (a b : PTm 2) (q F R S k x y i j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] inst2 (pairAddress a b) (i*k+j) (pairData q F R S k x y) ≐
      inst2 a i x + inst2 b j y := by
  have dec := pair_decode i j k hj
  exact (pair_address_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (congrAdd (congrInst2 _ dec.andE₁ (.eqRefl _)) (congrInst2 _ dec.andE₂ (.eqRefl _)))

theorem pair_coeff_block (c d : PTm 2) (q F R S k x y i j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] inst2 (pairCoeff c d) (i*k+j) (pairData q F R S k x y) ≐
      coeffMul q F R S (inst2 c i x) (inst2 d j y) := by
  have dec := pair_decode i j k hj
  exact (pair_coeff_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (mul_pair_congr _ _ _ _ (congrInst2 _ dec.andE₁ (.eqRefl _)) (congrInst2 _ dec.andE₂ (.eqRefl _)))

#print axioms pair_address_at
#print axioms pair_coeff_at
#print axioms pair_address_block
#print axioms pair_coeff_block

end LeanProofs.IPRA.Algebra.FiniteSeries
