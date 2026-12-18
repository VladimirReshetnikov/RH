import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicRadius
import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Commutation
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicPowers.Specialization

/-!
# Radius and nonzero norms after simultaneous substitution of powers

When the matrices act on one cyclotomic block, read the actual
valuation of Z−I and the normalized valuations of the determinants
of the evaluations P(Zʲ−I) directly from the specialization result.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open CyclotomicAverage (root targets target_at)
open PrimePowerGauss (denom)
open RationalCyclicAction (difference commutes commute_id commute_power commute_difference flip)
open RationalCyclotomicLattice (action localValue node_localValue localValue_determinant)
open private commute_sub from IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicGrid
open RationalLocalExceptional (natVal subst_natVal)
open RationalMatrixAlgebra
open RationalMatrixHorner (point subst_point input integral central point_integral point_commutes)
open RationalMatrixTraceAndProjectors (matSub)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {X T J : PTm 2} {p U m H h i N z K r L M C B x j Z : PTm n}

theorem result_radius (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (large : Γ ⊢[PRAAx] le (bound p M L C B) H) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (e : Γ ⊢[PRAAx] result X T J p U m H N z K M r L C B) :
    let Z := pick X T J p U m H N z K M L C B
    Γ ⊢[PRAAx] valLE (localValue p U m H (matSub Z (identityMat m) m m)) (valFin r (L*M)) :=
  valLE_trans (node_localValue _ hp s dim (le_of_lt (lt_of_lt_of_le e.andE₂.andE₁ large))).andE₁
    e.andE₂.andE₂.andE₂.andE₁

theorem argument_commutes (p U m H h i j : PTm n) :
    Γ ⊢[PRAAx] commutes (argument (root p U m H h i) m j) (difference U m) m :=
  commute_sub (commute_difference (flip (commute_power _ (commute_power _
    (commute_power _ (matEq_refl _ _ _)))))) (flip (commute_id _ _))

def norm (m N x Z j : PTm n) := determinant (point m N x (argument Z m j) N) m
ipra_subst norm [subst_determinant,subst_point,subst_argument]

def normCost (p m N x Z j : PTm n) := valFin (natVal p (norm m N x Z j)) m
ipra_subst normCost [subst_valFin,subst_natVal,subst_norm]

theorem norm_of_finite (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hN : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] integral input p m N x)
    (c : Γ ⊢[PRAAx] central m N x (difference U m))
    (f : Γ ⊢[PRAAx] valIsFin (evaluate p U m H N x (root p U m H h i) j)) :
    let Z := root p U m H h i
    Γ ⊢[PRAAx] nonzero (norm m N x Z j) ⋏
      valEq (evaluate p U m H N x Z j) (normCost p m N x Z j) :=
  localValue_determinant hp s dim (point_commutes N hN c (argument_commutes _ _ _ _ _ _ _))
    (point_integral N hp hN (argument_integral _ _ _ hp s) a) f

theorem each_at {k : PTm n} (e : Γ ⊢[PRAAx] each X T J p U m H N z K Z C)
    (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] valLE (evaluate p U m H N (inst2 X k z) Z (inst2 J k z))
      (valAdd (inst2 T k z) (valFin one C)) := by
  ipra_specialize e at k as y with [hk] using [each,subst_valLE,subst_evaluate,subst_inst2,
    subst_valAdd,subst_valFin]
  exact y

theorem result_norm {k : PTm n} (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hN : Γ ⊢[PRAAx] le one N)
    (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L)
    (f : Γ ⊢[PRAAx] valIsFin (valSum T K z))
    (e : Γ ⊢[PRAAx] result X T J p U m H N z K M r L C B)
    (hk : Γ ⊢[PRAAx] lt k K) (c : Γ ⊢[PRAAx] central m N (inst2 X k z) (difference U m)) :
    let Z := pick X T J p U m H N z K M L C B
    let x := inst2 X k z
    let j := inst2 J k z
    Γ ⊢[PRAAx] nonzero (norm m N x Z j) ⋏
      valEq (evaluate p U m H N x Z j) (normCost p m N x Z j) ⋏
      valLE (normCost p m N x Z j) (valAdd (inst2 T k z) (valFin one C)) := by
  have a := each_at e.andE₂.andE₂.andE₂.andE₂.andE₁ hk
  have y := valIsFin_of_valLE_fin a
    (valAdd_isFin (valIsFin_of_valLE_fin (valSum_le_of_mem _ _ hk) f) (valFin_isFin _ _))
  have d := norm_of_finite hp s dim hN (target_at t hk).andE₁ c y
  exact .andI d.andE₁ (.andI d.andE₂ (valLE_trans d.andE₂.andE₂ a))

#print axioms result_radius
#print axioms argument_commutes
#print axioms norm_of_finite
#print axioms each_at
#print axioms result_norm

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers
