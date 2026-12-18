import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitExponentCycle
import IPRADerivations.Foundations.SignedFiberSquares

/-! # Counting equal minimal-polynomial labels

Read the polynomial of the ith generator power by its degree and
lower word. Its label occurs exactly as often as the degree. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteImageIndicators (misses sum_image)
open LeanProofs.IPRA.Foundations.SignedFiberSquares (sizes count indicator_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H g i j k : PTm n}

def data (p d H g : PTm n) := pairT (pairT p d) (pairT H g)

def degreeCode : PTm 2 :=
  let p := fstT (fstT (var 1))
  let d := sndT (fstT (var 1))
  let H := fstT (sndT (var 1))
  let g := sndT (sndT (var 1))
  degree p d H (power p d H g (var 0))

def lowerCode : PTm 2 :=
  let p := fstT (fstT (var 1))
  let d := sndT (fstT (var 1))
  let H := fstT (sndT (var 1))
  let g := sndT (sndT (var 1))
  lower p d H (power p d H g (var 0))

def label : PTm 2 := pairT degreeCode lowerCode

ipra_subst data

theorem degree_at (p d H g i : PTm n) :
    Γ ⊢[PRAAx] inst2 degreeCode i (data p d H g) ≐ degree p d H (power p d H g i) := by
  unfold data
  ipra_eval [degreeCode,subst_degree,subst_power]

theorem lower_at (p d H g i : PTm n) :
    Γ ⊢[PRAAx] inst2 lowerCode i (data p d H g) ≐ lower p d H (power p d H g i) := by
  unfold data
  ipra_eval [lowerCode,subst_lower,subst_power]

theorem label_at (i z : PTm n) :
    inst2 label i z = pairT (inst2 degreeCode i z) (inst2 lowerCode i z) := by
  simp only [label,inst2,subst_pairT]

theorem relation_at (f : Γ ⊢[PRAAx] valid p d H) (g i : PTm n) :
    Γ ⊢[PRAAx] relation p d H (power p d H g i)
      (inst2 degreeCode i (data p d H g)) (inst2 lowerCode i (data p d H g)) := by
  ipra_rw [degree_at,lower_at] using [subst_relation]
  exact minimal f (power_lt f _ _)

theorem label_hit (f : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g)
    (hj : Γ ⊢[PRAAx] lt j (size p d))
    (same : Γ ⊢[PRAAx] inst2 label i (data p d H g) ≐ inst2 label j (data p d H g)) :
    Γ ⊢[PRAAx] neg (misses exponents (inst2 degreeCode i (data p d H g)) (indices p d i) j) := by
  rw [label_at,label_at] at same
  have de := (fst_pair _ _).eqSymm.eqTrans ((congrFst same).eqTrans (fst_pair _ _))
  have lo := (snd_pair _ _).eqSymm.eqTrans ((congrSnd same).eqTrans (snd_pair _ _))
  have v := relation_at f g j
  ipra_rw [de.eqSymm,lo.eqSymm] at v using [subst_relation]
  exact reached hg hj (relation_at f g i) v

theorem label_on_orbit (f : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] member p d g)
    (a : Γ ⊢[PRAAx] inst2 exponents k (indices p d i) ≐ j) :
    Γ ⊢[PRAAx] inst2 label i (data p d H g) ≐ inst2 label j (data p d H g) := by
  have val := exponent_value f hg i k
  ipra_rw [a] at val using [subst_power]
  have b := labels_conjugate f (power_lt f g i) k
  dsimp only at b
  ipra_rw [val.eqSymm] at b using [subst_degree,subst_lower]
  rw [label_at,label_at]
  exact congrPairT ((degree_at _ _ _ _ _).eqTrans (b.andE₁.eqTrans (degree_at _ _ _ _ _).eqSymm))
    ((lower_at _ _ _ _ _).eqTrans (b.andE₂.eqTrans (lower_at _ _ _ _ _).eqSymm))

theorem label_miss (f : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] member p d g)
    (ne : Γ ⊢[PRAAx] neg (inst2 label i (data p d H g) ≐ inst2 label j (data p d H g))) :
    Γ ⊢[PRAAx] misses exponents (inst2 degreeCode i (data p d H g)) (indices p d i) j := by
  unfold misses
  ipra_enter [_hk] with [f,hg,ne] using [subst_valid,subst_member,subst_indices,subst_data,subst_inst2]
  exact .impI (ne.wk.impE (label_on_orbit f.wk hg.wk .hyp0))

theorem cardinality (f : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g)
    (i : PTm n) :
    Γ ⊢[PRAAx] count label (size p d) (data p d H g) i ≐ inst2 degreeCode i (data p d H g) := by
  refine sum_image (enumeration hg.andE₁ (relation_at f g i)) ?_
  ipra_enter [hj] with [f,hg] using
    [subst_valid,subst_generator,subst_indices,subst_data,subst_inst2,subst_size,
     Foundations.FiniteImageIndicators.subst_indicator]
  ipra_scope j sh Δ shifting [p,d,H,g,i]
  let z := data p' d' H' g'
  have v := indicator_at (Γ := Δ) label (inst2 label i' z) j z
  ipra_cases (eq_or_ne (inst2 label i' z) (inst2 label j z)) as [same,ne] with [v,f,hg,hj]
  · exact .orI₂ (.andI (v.eqTrans (eqb_of_eq same)) (label_hit f hg hj same))
  · exact .orI₁ (.andI (v.eqTrans (eqb_of_ne ne)) (label_miss f hg.andE₁ ne))

theorem label_sizes (f : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g) :
    Γ ⊢[PRAAx] sizes label degreeCode (size p d) (data p d H g) := by
  unfold sizes
  ipra_enter [_hi] with [f,hg] using
    [subst_valid,subst_generator,subst_size,subst_data,subst_inst2,Foundations.SignedFiberSquares.subst_count]
  exact cardinality f hg _

#print axioms label_sizes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal
