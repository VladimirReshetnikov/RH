import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Algebra.DividedPowers.DescendedSepticCertificate
import IPRADerivations.Algebra.DividedPowers.DescendedSepticResidue
import IPRADerivations.Algebra.DividedPowers.OrdinaryCubic
import IPRADerivations.Algebra.DividedPowers.OrdinaryRationalResidue
import IPRADerivations.Algebra.DividedPowers.PolynomialMapAction
import IPRADerivations.Algebra.DividedPowers.TableDerivativeFactor

/-! # Reducing the computed parameter action modulo the degree-seven speed

A coefficient map into characteristic seven kills the speed 2w − 1.
The same three row tests that certify the differential equations
then give exactly the seventh power in the target jet ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients TableRing RationalMap

private theorem mapped_values {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : R →+* S) (f : S →+* T) (w : R) (u : S) :
    let val (r : ℕ → R) := f (finiteValue (fun j => g (r j)) u 12)
    val (descendedRowA w) = descendedA (f (g w)) (f u) ∧
    val (descendedRowB w) = descendedB (f (g w)) (f u) ∧
    val (descendedRowC w) = descendedC (f (g w)) (f u) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    norm_num [map_ofNat, finiteValue, descendedRowA, descendedRowB, descendedRowC,
      descendedA, descendedB, descendedC] <;> ring

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem jet_modulus_num (j : ℕ) (h : Γ ⊢[PRAAx] num j ≐ c.q) :
    (j : Jet c) = 0 := by
  let b := atLength c one
  let G := initialJet b c.N (le_refl one)
  have pos := table_modulus_pos c
  have self : Γ ⊢[PRAAx] dvd c.q (num j) :=
    dvd_of_eq' (Common.pos_of_one_le pos) (h.eqTrans (Common.mul_one_right c.q).eqSymm)
  have eq : (j : Carrier b) = 0 := by
    rw [← table_scalar_num]
    exact (constant_table_congr b (ModularCoefficients.coeff_scale_dvd _ _ _ _ pos self)).trans
      (constant_table_zero b)
  exact (map_natCast G j).symm.trans ((congrArg G eq).trans (map_zero G))

theorem jet_map_descended (b : TableContext Γ) (f : PTm 2) (x a z A B C : PTm n) (w : Carrier c)
    (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (modulus : Γ ⊢[PRAAx] num 7 ≐ b.q)
    (hz : Γ ⊢[PRAAx] inst2 f z x ≐ coeffZero b.q b.F)
    (hd : Γ ⊢[PRAAx] le one c.N) (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (hB₀ : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (ha : constantTable c a ^ 2 = 6 + 3 * w)
    (speed : constantTable c z = 2 * w - 1)
    (hA : ∀ j, j ≤ 12 → rowValue c A j = descendedRowA w j)
    (hB : ∀ j, j ≤ 12 → rowValue c B j = descendedRowB w j)
    (hC : ∀ j, j ≤ 12 → rowValue c C j = descendedRowC w j) :
    let N := succ c.N
    Γ ⊢[PRAAx] jetMap f N x (polynomialMapAction c.q c.F c.R c.S c.N a (num 11) A B C) ≐
      jetMonomial b.q b.F N (num 7) (coeffUnit b.q b.F b.R b.S) := by
  intro N
  let s := atLength c N
  let t := atLength b N
  let F := jetMapHom s b f x hom
  let G := initialJet c N hd
  let Y := indeterminateJet c.q c.F c.R c.S N
  let U := cubicIteration c.q c.F c.R c.S c.N a c.N
  let E := evalJet c.q c.F c.R c.S (num 12) N U
  have u := cubic_iteration_initial c.q c.F c.R c.S c.N a c.N (table_modulus_pos c)
  refine jet_map_rational_action c b f x a U (E A) (E B) (E C) 7 hom odd
    (eval_jet_unit_at_zero _ _ _ _ _ _ _ _ c.hq c.hF c.hR u hB₀) ?_
  have hh : (7 : Jet t) = 0 := by simpa using jet_modulus_num t 7 modulus
  have hw : 2 * F (G w) - 1 = 0 := by
    rw [← map_one F, ← map_ofNat F, ← map_mul, ← map_sub,
      ← map_one G, ← map_ofNat G, ← map_mul, ← map_sub, ← speed]
    exact (congrArg F (initialJet_constant c N hd z)).trans
      ((jetMapHom_constant s b f x hom z).trans ((constant_congr t hz).trans (constant_empty t)))
  have h : F (constant s a) ^ 2 = 6 + 3 * F (G w) := by
    have h := congrArg F (congrArg G ha)
    simp only [map_pow, map_add, map_mul, map_ofNat] at h
    exact (congrArg (fun u => F u ^ 2) (initialJet_constant c N hd a).symm).trans h
  have curve : F (ofJet s Y) ^ 2 + F (constant s a) * F (ofJet s U) * F (ofJet s Y) =
      F (ofJet s U) + F (ofJet s U)^3 := by
    simp only [← map_pow, ← map_add, ← map_mul]
    exact congrArg F (ordinary_cubic c a)
  obtain ⟨xa,xb,xc⟩ := descended_frobenius _ _ _ _ hh hw h curve
  obtain ⟨vA,vB,vC⟩ := mapped_values G F w (ofJet s U)
  dsimp only at vA vB vC
  have value (P : PTm n) (r : ℕ → Carrier c) (hp : ∀ j, j ≤ 12 → rowValue c P j = r j) :
      F (ofJet s (E P)) = F (finiteValue (fun j => G (r j)) (ofJet s U) 12) :=
    congrArg F (of_jet_finite_of_rows c N hd U P 12 r hp)
  change F (ofJet s (E B)) = 1 ∧ F (ofJet s (E C)) * (2 * F (ofJet s Y) +
    F (constant s a) * F (ofJet s U)) = 2 * F (ofJet s Y)^7 + F (constant s a) * F (ofJet s (E A))
  rw [value A _ hA, value B _ hB, value C _ hC, vA, vB, vC, xa, xb]
  exact ⟨rfl,xc⟩

#print axioms jet_modulus_num
#print axioms jet_map_descended

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
