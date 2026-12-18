import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMatrixComparison

/-!
# Reading matrix tableaux as valuation rows

The coefficient body and the unweighted divided differences use the
fixed level H throughout. The synthetic-division rows add the weight
(r+i)/d to the entry at order r and coefficient i.
-/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open PrimePowerGauss (denom denom_pos subst_denom)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCyclotomicLattice (localValue subst_localValue action valid_of_action)
open RationalLatticeDivisibility (gauge_measured zero_inf)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m h H x y z r i N : PTm n} {A F D : PTm 2}

def data (p U m H x : PTm n) := pairT (pairT p U) (pairT m (pairT H x))
ipra_subst data

def read (F : PTm 2) (y r i : PTm n) := inst2 F i (pairT r y)
ipra_subst read [subst_inst2]

private def coeff (A : PTm 2) (i x : PTm n) := inst2 A i x
ipra_subst coeff [subst_inst2]

def coefficients (A : PTm 2) : PTm 2 :=
  let a := var (n := 2) 1
  localValue (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (fstT (sndT (sndT a)))
    (coeff A (var 0) (sndT (sndT (sndT a))))

def values (D : PTm 2) : PTm 2 :=
  let a := sndT (var (n := 2) 1)
  localValue (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (fstT (sndT (sndT a)))
    (read D (sndT (sndT (sndT a))) (fstT (var 1)) (var 0))

def weights (F : PTm 2) : PTm 2 :=
  let r := fstT (var (n := 2) 1)
  let b := sndT (var (n := 2) 1)
  weighted (read (values F) (sndT b) r (var 0)) (r+var 0) (fstT b)

def source (p U m H h y : PTm n) := pairT (denom p h) (data p U m H y)
ipra_subst source [subst_denom,subst_data]

theorem coefficients_at (A : PTm 2) (p U m H x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (coefficients A) i (data p U m H x) ≐ localValue p U m H (inst2 A i x) := by
  change Γ ⊢[PRAAx] inst2 (coefficients A) i (data p U m H x) ≐ localValue p U m H (coeff A i x)
  ipra_eval [coefficients,data,subst_localValue,subst_coeff]

theorem values_at (D : PTm 2) (p U m H z r i : PTm n) :
    Γ ⊢[PRAAx] inst2 (values D) i (pairT r (data p U m H z)) ≐
      localValue p U m H (read D z r i) := by
  ipra_eval [values,data,subst_localValue,subst_read]

theorem weights_at (F : PTm 2) (p U m H h y r i : PTm n) :
    Γ ⊢[PRAAx] inst2 (weights F) i (pairT r (source p U m H h y)) ≐
      weighted (localValue p U m H (read F y r i)) (r+i) (denom p h) := by
  refine Prf.eqTrans (t := weighted (read (values F) (data p U m H y) r i) (r+i) (denom p h)) ?_ ?_
  · ipra_eval [weights,source,subst_weighted,subst_read]
  · unfold read
    ipra_rw [values_at] using [subst_weighted]

theorem initial_at (p U m H h : PTm n) (a : Γ ⊢[PRAAx] read F y zero i ≐ inst2 A i x) :
    Γ ⊢[PRAAx] valEq (inst2 (weights F) i (pairT zero (source p U m H h y)))
      (inst2 (gaussWeightBody (coefficients A)) i
        (pairT (data p U m H x) (pairT one (denom p h)))) := by
  refine valEq_trans (valEq_of_eq (weights_at _ _ _ _ _ _ _ _ _))
    (valEq_trans ?_ (valEq_symm (valEq_of_eq (gaussWeightBody_eval _ _ _ _ _))))
  unfold weighted gaussWeight
  ipra_rw [a,zero_add,Common.mul_one_right,coefficients_at] using
    [subst_valEq,subst_valAdd,subst_valFin,subst_localValue]
  exact valEq_refl _

theorem terminal_at (r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (t : Γ ⊢[PRAAx] action p U m H)
    (int : Γ ⊢[PRAAx] integralRect p (read F y r i) m m)
    (e : Γ ⊢[PRAAx] matEq (read F y r i) (zeroMat m m) m m) (h : PTm n) :
    Γ ⊢[PRAAx] valIsInf (inst2 (weights F) i (pairT r (source p U m H h y))) := by
  have a := valid_of_action hp t
  exact (valIsInf_congr (weights_at _ _ _ _ _ _ _ _ _).eqSymm).impE
    (valAdd_inf_left _ (zero_inf a (gauge_measured a int) e))

private theorem weighted_eq (u d : PTm n) {i j : PTm n} (e : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] weighted u i d ≐ weighted u j d := by ipra_rw [e] using [subst_weighted]

private theorem weight_to_row (F : PTm 2) (p U m H h y r i : PTm n) {j : PTm n}
    (e : Γ ⊢[PRAAx] r+i ≐ j) :
    Γ ⊢[PRAAx] valEq (weighted (localValue p U m H (read F y r i)) j (denom p h))
      (inst2 (weights F) i (pairT r (source p U m H h y))) :=
  valEq_of_eq ((weights_at F p U m H h y r i).eqTrans (weighted_eq _ _ e)).eqSymm

theorem remainder_at (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m H)
    (hh : Γ ⊢[PRAAx] le h H)
    (s : Γ ⊢[PRAAx] synthetic p U m H h r (read F y r zero) (read D z r zero)
      (read F y (succ r) zero)) :
    Γ ⊢[PRAAx] valLE (valMin (inst2 (weights F) zero (pairT (succ r) (source p U m H h y)))
      (inst2 (DividedDifferences.firstColumn (values D)) r (data p U m H z)))
      (inst2 (weights F) zero (pairT r (source p U m H h y))) := by
  rw [DividedDifferences.firstColumn_at]
  have b := add_weight r (denom_pos h hp.andE₁) (compare_synthetic hp t hh s).andE₁
  refine valLE_congr (valMin_congr (weight_to_row F p U m H h y (succ r) zero (add_zero _))
    (valEq_of_eq (values_at D p U m H z r zero).eqSymm))
    (weight_to_row F p U m H h y r zero (add_zero _)) ?_
  exact valLE_trans (valMin_comm _ _).andE₁
    (valLE_trans (valMin_mono (valAdd_le_left _ _) (valLE_refl _)) b)

theorem neighbors_at (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m H)
    (hh : Γ ⊢[PRAAx] le h H)
    (s : Γ ⊢[PRAAx] synthetic p U m H h r (read F y r (succ i)) (read F y (succ r) i)
      (read F y (succ r) (succ i))) :
    Γ ⊢[PRAAx] NewtonDeflation.neighbors (weights F) (weights F)
      (pairT r (source p U m H h y)) (pairT (succ r) (source p U m H h y)) i := by
  have a := compare_synthetic hp t hh s
  have b := denom_pos h hp.andE₁
  have x := weight_to_row F p U m H h y r (succ i) (add_succ (Γ := Γ) r i)
  have y1 := weight_to_row F p U m H h y (succ r) i (succ_add (Γ := Γ) r i)
  have y2 := weight_to_row F p U m H h y (succ r) (succ i)
    ((add_succ (Γ := Γ) (succ r) i).eqTrans (congrSucc (succ_add r i)))
  exact .andI (valLE_congr (valMin_congr y1 y2) x (add_weight _ b a.andE₁))
    (valLE_congr (valMin_congr x y2) y1 (add_weight _ b a.andE₂))

theorem adjacent_at (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m H)
    (hh : Γ ⊢[PRAAx] le h H) (small : Γ ⊢[PRAAx] lt (succ r) (pw p h))
    (s : Γ ⊢[PRAAx] consecutive p U m H h i (succ r) (read D z r i) (read D z r (succ i))
      (read D z (succ r) i)) :
    Γ ⊢[PRAAx] DividedDifferences.adjacent (values D) (data p U m H z) r i
      (inst2 PrimePowerGauss.lossBody r (pairT p (denom p h))) := by
  exact valLE_congr (valMin_congr
      (valEq_of_eq (values_at D p U m H z r i).eqSymm)
      (valEq_of_eq (values_at D p U m H z r (succ i)).eqSymm))
    (valAdd_congr (valEq_of_eq (values_at D p U m H z (succ r) i).eqSymm)
      (valEq_of_eq (PrimePowerGauss.loss_at p (denom p h) r).eqSymm))
    (compare_consecutive hp t hh small s)

#print axioms initial_at
#print axioms remainder_at
#print axioms neighbors_at
#print axioms adjacent_at

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMatrix
