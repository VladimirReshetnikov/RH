import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMatrixSpecialization
import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Slices
import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Integral

/-!
# Matrix Horner evaluation at the restricted cyclotomic nodes

Both tableau readers have a single parameter packet. The only
variable data are the coefficients, the prime, the fixed integral
action and the chosen level.
-/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockTriangular (zeroMat matAdd subst_matAdd)
open RationalCyclicAction (gridNode subst_gridNode commutes subst_commutes flip commute_power commute_id)
open RationalCyclotomicLattice (action subst_action restrict subst_restrict restrict_action node_integral)
open private RationalCyclotomicLattice.commute_sub from
  IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicGrid
open RationalMatrixAlgebra
open RationalMatrixHorner

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H h N i : PTm n}

def nodes : PTm 2 :=
  gridNode (sndT (sndT (var 1))) (fstT (sndT (var 1))) (fstT (var 1)) (var 0)

def nodeData (p U m H h : PTm n) := pairT p (pairT m (restrict U m p H h))
ipra_subst nodeData [subst_restrict]

theorem nodes_at (p U m H h i : PTm n) :
    Γ ⊢[PRAAx] inst2 nodes i (nodeData p U m H h) ≐ gridNode (restrict U m p H h) m p i := by
  ipra_eval [nodes,nodeData,subst_gridNode]

theorem integral_nodes (N : PTm n) (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hh : Γ ⊢[PRAAx] le h H) : Γ ⊢[PRAAx] integral nodes p m N (nodeData p U m H h) := by
  unfold integral
  ipra_enter [hi] with [hp,s,hh] using
    [subst_integralRect,subst_inst2,subst_nodeData,subst_prime,subst_action]
  ipra_rw [nodes_at] using [subst_integralRect]
  exact node_integral _ hp (restrict_action hp s hh)

theorem commute_nodes (V m p i j : PTm n) :
    Γ ⊢[PRAAx] commutes (gridNode V m p i) (gridNode V m p j) m := by
  have c : Γ ⊢[PRAAx] commutes (gridNode V m p j) V m :=
    RationalCyclotomicLattice.commute_sub (flip (commute_power _ (matEq_refl _ _ _))) (flip (commute_id _ _))
  exact RationalCyclotomicLattice.commute_sub (flip (commute_power _ c)) (flip (commute_id _ _))

theorem commuting_nodes (p U m H h N i : PTm n) :
    Γ ⊢[PRAAx] commuting nodes m N (nodeData p U m H h) i := by
  unfold commuting
  ipra_enter [hq] using [subst_commutes,subst_inst2,subst_nodeData]
  ipra_rw [nodes_at,nodes_at] using [subst_commutes]
  exact commute_nodes _ _ _ _ _

def packet (p U m H h x N : PTm n) := args m N x (nodeData p U m H h)
ipra_subst packet [subst_args,subst_nodeData]

def quotientBody (A : PTm 2) : PTm 2 :=
  let a := sndT (var (n := 2) 1)
  quotient A nodes (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT (var 1)) (var 0)

def dividedBody (A : PTm 2) : PTm 2 :=
  let a := sndT (var (n := 2) 1)
  divided A nodes (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT (var 1)) (var 0)

theorem read_quotient (A : PTm 2) (p U m H h x N r i : PTm n) :
    Γ ⊢[PRAAx] read (quotientBody A) (packet p U m H h x N) r i ≐
      quotient A nodes m N x (nodeData p U m H h) r i := by
  ipra_eval [read,quotientBody,packet,args,subst_quotient]

theorem read_divided (A : PTm 2) (p U m H h x N r i : PTm n) :
    Γ ⊢[PRAAx] read (dividedBody A) (packet p U m H h x N) r i ≐
      divided A nodes m N x (nodeData p U m H h) r i := by
  ipra_eval [read,dividedBody,packet,args,subst_divided]

def evaluate (A : PTm 2) (p U m H h x N i t : PTm n) :=
  horner A nodes m N x (nodeData p U m H h) i t
ipra_subst evaluate [subst_horner,subst_nodeData]

theorem evaluate_zero (A : PTm 2) (p U m H h x : PTm n)
    (hi : Γ ⊢[PRAAx] le i N) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] matEq (evaluate A p U m H h x N i zero) (zeroMat m m) m m :=
  horner_zero _ _ _ _ _ hi hN

theorem evaluate_step (A : PTm 2) (p U m H h x t : PTm n)
    (hi : Γ ⊢[PRAAx] le i N) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] evaluate A p U m H h x N i (succ t) ≐
      matAdd (inst2 A (pred (monus N t)) x)
        (matMul (evaluate A p U m H h x N i t) (gridNode (restrict U m p H h) m p i) m m m) m m := by
  refine Prf.eqTrans (horner_step _ _ _ _ _ _ hi hN) ?_
  ipra_rw [nodes_at] using [subst_matAdd,subst_matMul]

#print axioms integral_nodes
#print axioms commuting_nodes
#print axioms read_quotient
#print axioms read_divided
#print axioms evaluate_zero
#print axioms evaluate_step

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMatrix
