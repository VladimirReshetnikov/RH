import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrincipalProducts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PeriodicPairWitness

/-! # Jacobi divisibility from small tables and principal products

The same pair of auxiliary residues is used at every unit. Only the
slope solving the matching congruence may depend on that unit.
A separate extra row supplies the distinguished nonzero label.
The table bounds and principal product identities remain hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs)
open LeanProofs.IPRA.Foundations.SumLabelFold (preservesAdd subst_preservesAdd)
open ModularArithmetic (pairTable matchingTables subst_matchingTables matching_label periodic_pair_detect)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (B L V : PTm 2) (op : PTm 3) (C G : PTm 2) (x : ZB)
variable {p k M y u s t z a v w r d q h c : PTm n}

def unitTables (M m s t z v a w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ (gcd (var 0) (Syn.shift M) ≐ one) ⟶
    dvd (Syn.shift m) (zabs (x.val (var 0) (Syn.shift v) - ZT.ofNat (inst2 C (var 0) (Syn.shift a)))) ⋏
    matchingTables B L V (Syn.shift m) (pairT (var 0) (Syn.shift z)) (Syn.shift w)
      (inst2 G (var 0) (Syn.shift a)) (Syn.shift s) (Syn.shift t) (inst2 C (var 0) (Syn.shift a)))
ipra_subst unitTables [↓Gcd.subst_gcd,dvd,rem,subst_ap2,subst_zabs,ZT.subst_sub,ZT.subst_ofNat,
  ZB.subst_val,subst_inst2,subst_matchingTables,subst_pairT]

theorem labels_of_tables (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (unit : Γ ⊢[PRAAx] neg (dvd p s)) (off : Γ ⊢[PRAAx] dvd (pw p k) t)
    (law : Γ ⊢[PRAAx] preservesAdd V op w)
    (period : Γ ⊢[PRAAx] inst2 V (pw p k) w ≐ inst2 V zero w)
    (tabs : Γ ⊢[PRAAx] unitTables B L V C G x M (pw p k) s t z v a w) :
    Γ ⊢[PRAAx] primeLabels V C G x M (pw p k) v a w := by
  have rows := tabs.allOpen
  simp only [Syn.shift,pw,subst_ap2] at rows
  unfold primeLabels
  ipra_enter [hu,uu] with [hp,hk,unit,off,law,period] using
    [Fermat.subst_prime,↓Gcd.subst_gcd,dvd,rem,pw,subst_ap2,subst_preservesAdd,subst_inst2]
  have data := (rows.wk2.impE hu).impE uu
  exact .andI data.andE₁ (matching_label B L V op hp hk unit off law period data.andE₂)

theorem tests_of_tables (hp : Γ ⊢[PRAAx] prime p)
    (unit : Γ ⊢[PRAAx] neg (dvd p s)) (off : Γ ⊢[PRAAx] dvd (pw p (succ k)) t)
    (law : Γ ⊢[PRAAx] preservesAdd V op w)
    (period : Γ ⊢[PRAAx] inst2 V (pw p (succ k)) w ≐ inst2 V zero w)
    (hy : Γ ⊢[PRAAx] dvd (pw p k) y)
    (witness : Γ ⊢[PRAAx] pairTable B L V (pw p (succ k)) d w r y)
    (miss : Γ ⊢[PRAAx] neg (r ≐ inst2 V zero w))
    (tabs : Γ ⊢[PRAAx] unitTables B L V C G x M (pw p (succ k)) s t z v a w)
    (prod : Γ ⊢[PRAAx] principalProducts V op G q h M c a w) :
    Γ ⊢[PRAAx] primeZeros x q h M (pw p (succ k)) c v := by
  have labels := labels_of_tables B L V op C G x hp (Common.one_le_succ k) unit off law period tabs
  have detect := periodic_pair_detect B L V op law period witness miss
  exact (fixedProducts V op C G).prime_zeros x hp hy (.andI law (.andI period detect))
    (family_of_products V op C G x labels prod)

#print axioms subst_unitTables
#print axioms labels_of_tables
#print axioms tests_of_tables

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
