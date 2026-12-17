import IPRADerivations.Algebra.DividedPowers.TableRingEquiv
import IPRADerivations.Algebra.DividedPowers.TableCoefficientMap
import IPRADerivations.Algebra.FiniteSeries.TowerResidueExact

/-! # The residue map of a ramified tower is onto, for divided-power tables

For the tower packet `𝒜' = (ℤ/q)[Y]/(f₀(Y)^D − pU₀)` and its residue packet
`𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)`, evaluation at the generator of `𝒜'` is a section
of the residue map on coefficient vectors (`tower_residue_section`). Applied
to every entry it gives a preimage of every class of tables
(`tower_table_section`), so the induced homomorphism of table rings is onto
(`tower_table_surjective`). With `tower_table_kernel` the residue map of the
table rings is a quotient by `X^I`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation
  subst_generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
/-- The entries of `A` above the index `a` are divisible by `q`. -/
private def highDivisible (q N A a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
    dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
ipra_subst highDivisible [subst_entry,dvd,Syn.subst_shift,Syn.shift_subst]

/-- Evaluation at the generator, entry by entry, is a section of the residue map on tables. -/
theorem tower_table_section (p q F G N A D I E a S T U0 L Z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let x := pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)
    let y := packedEvalData q F R S (basis q F one) G
    let c : TableContext Γ := ⟨q, F, R, S, L, hq, le_trans Common.one_le_two hF,
      generator_relation_lt q F _ (le_trans Common.one_le_two hq)⟩
    let b : TableContext Γ := ⟨p, G, r, T, L, hp, le_trans Common.one_le_two hG,
      generator_relation_lt p G _ (le_trans Common.one_le_two hp)⟩
    let hom := (tower_residue_parameter p q F G N A D I E a S T U0 hp hq hd hF hFD size hG hGI
      hIE haN lead high).andE₁
    coefficientMap c b (composeBody projectBody packedEvalBody) x hom (le_refl L)
        (ofTable c (jetMap packedEvalBody L y Z)) = ofTable b Z := by
  intro R r x y c b hom
  have high' : Γ ⊢[PRAAx] highDivisible q N A a := high
  refine of_table_reduced_entries b _ _ ?_
  show Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
    entry (Syn.shift (jetMap (composeBody projectBody packedEvalBody) L
      (pairT (pairT p F) (packedEvalData p G (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F))
      (jetMap packedEvalBody L
        (packedEvalData q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S (basis q F one) G) Z))) (var 0) ≐
    coeffScale (Syn.shift p) (Syn.shift G) one (entry (Syn.shift Z) (var 0)))
  ipra_enter [hj] with [hp,hq,hd,hF,hFD,size,hG,hGI,hIE,haN,lead,high'] using
    [subst_jetMap,subst_packedEvalData,subst_basis,subst_generatorRelation,
     subst_substitutionVector,subst_coeffScale,subst_coeffZero,subst_entry,subst_inst2,
     subst_highDivisible,dvd,pw]
  ipra_scope j sh Δ shifting [p,q,F,G,N,A,D,I,E,a,S,T,U0,L,Z]
  refine (jet_map_at _ L' _ _ j hj).eqTrans ?_
  refine (congrInst2 _ ((jet_map_at packedEvalBody L' _ Z' j hj).eqTrans
    (monic_eval_at _ _ _ _ _ _ _)) (.eqRefl _)).eqTrans ?_
  exact tower_residue_section p' q' F' G' N' A' D' I' E' a' S' T' U0' (entry Z' j)
    hp hq hd hF hFD size hG hGI hIE haN lead high'

/-- The residue map of the table rings of a ramified tower is onto. -/
theorem tower_table_surjective (p q F G N A D I E a S T U0 L : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let x := pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)
    let c : TableContext Γ := ⟨q, F, R, S, L, hq, le_trans Common.one_le_two hF,
      generator_relation_lt q F _ (le_trans Common.one_le_two hq)⟩
    let b : TableContext Γ := ⟨p, G, r, T, L, hp, le_trans Common.one_le_two hG,
      generator_relation_lt p G _ (le_trans Common.one_le_two hp)⟩
    let hom := (tower_residue_parameter p q F G N A D I E a S T U0 hp hq hd hF hFD size hG hGI
      hIE haN lead high).andE₁
    Function.Surjective (coefficientMap c b (composeBody projectBody packedEvalBody) x hom (le_refl L)) := by
  intro R r x c b hom e
  induction e using table_ind b with
  | _ Z => exact ⟨_, tower_table_section p q F G N A D I E a S T U0 L Z
      hp hq hd hF hFD size hG hGI hIE haN lead high⟩

#print axioms tower_table_section
#print axioms tower_table_surjective

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
