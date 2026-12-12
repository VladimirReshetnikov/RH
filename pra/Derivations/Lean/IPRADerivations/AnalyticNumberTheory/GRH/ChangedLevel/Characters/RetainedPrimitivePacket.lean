import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelComposition
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelCharacterSamples
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelReflexivity
import IPRADerivations.Core.SearchParameters
import IPRADerivations.Core.LogicTactics

/-! A bounded search computes the least inducing modulus and a live
retained ordinal at that modulus. The matching condition is equality
with the actual target ordinal under the exact change-of-level program. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimitivePacket

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax
  (BFm formula formula_subst bit bit_subst bounded_reflection bit_cases)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' dvd_le' dvd_trans')
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open GeneratedExponentTables (count subst_count)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelExponentPacketValidity (subst_changedIndex)
open ChangedLevelReflexivity (changed_index_self)
open ChangedLevelComposition (changed_index_trans)
open ChangedLevelCharacterSamples (sample subst_sample induced_sample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def ordinalTest : PTm 4 :=
  monus one (eqb (changedIndex (var 1) (var 2) (var 0)) (var 3))

/-- The first live ordinal at `q` changing to the requested ordinal at
`Q`, or the count at `q` when there is no such ordinal. -/
def findOrdinal (q Q target : PTm n) : PTm n :=
  Search.Finite.mu ordinalTest (count q) ![q, Q, target]

@[simp] theorem subst_findOrdinal {m : ℕ} (σ : Fin n → PTm m) (q Q target : PTm n) :
    Syn.subst σ (findOrdinal q Q target) =
      findOrdinal (Syn.subst σ q) (Syn.subst σ Q) (Syn.subst σ target) := by
  simp only [findOrdinal, Search.Finite.subst_mu, subst_count]
  congr 1; funext i; fin_cases i <;> rfl

private theorem ordinal_test_at (i q Q target : PTm n) :
    Search.Finite.applyBody ordinalTest i ![q, Q, target] =
      monus one (eqb (changedIndex q Q i) target) := by
  simp [Search.Finite.applyBody, ordinalTest, subst_changedIndex]

private def modulusSyntax : BFm 3 :=
  .and (.lt zero (var 0)) (.and (.eq (rem (var 1) (var 0)) zero)
    (.lt (findOrdinal (var 0) (var 1) (var 2)) (count (var 0))))

private def modulusTest : PTm 3 := monus one (bit modulusSyntax ![var 0, var 1, var 2])

/-- The least positive divisor carrying the given retained character. -/
def conductor (Q target : PTm n) : PTm n :=
  Search.Finite.mu modulusTest (succ Q) ![Q, target]

/-- Its computed live ordinal. -/
def primitiveOrdinal (Q target : PTm n) : PTm n :=
  findOrdinal (conductor Q target) Q target

@[simp] theorem subst_conductor {m : ℕ} (σ : Fin n → PTm m) (Q target : PTm n) :
    Syn.subst σ (conductor Q target) = conductor (Syn.subst σ Q) (Syn.subst σ target) := by
  simp only [conductor, Search.Finite.subst_mu, PTm.subst_succ]
  congr 1; funext i; fin_cases i <;> rfl
ipra_subst primitiveOrdinal

def induces (q i Q target : PTm n) : Fm PTm n :=
  lt zero q ⋏ dvd q Q ⋏ lt i (count q) ⋏ (changedIndex q Q i ≐ target)

ipra_subst induces [subst_changedIndex]

private theorem ordinal_found (q Q target i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (count q)) (h : Γ ⊢[PRAAx] changedIndex q Q i ≐ target) :
    Γ ⊢[PRAAx] lt (findOrdinal q Q target) (count q) :=
  (Search.Finite.search_found (by rw [ordinal_test_at]; exact Common.eqb_compl_zero_of_eq h) hi).andE₁

private theorem ordinal_read (q Q target : PTm n)
    (h : Γ ⊢[PRAAx] lt (findOrdinal q Q target) (count q)) :
    Γ ⊢[PRAAx] changedIndex q Q (findOrdinal q Q target) ≐ target := by
  have hz := (Search.Finite.search_spec (Γ := Γ) ordinalTest (count q) zero ![q, Q, target]).andE₂.andE₁.impE h
  rw [ordinal_test_at] at hz
  exact Common.eq_of_eqb_compl_zero hz

private theorem modulus_test_at (q Q target : PTm n) :
    Search.Finite.applyBody modulusTest q ![Q, target] =
      monus one (bit modulusSyntax ![q, Q, target]) := by
  simp [Search.Finite.applyBody, modulusTest, bit_subst]
  congr 2; funext i; fin_cases i <;> rfl

private theorem modulus_reflects (q Q target : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (bit modulusSyntax ![q, Q, target] ≐ one)
      (lt zero q ⋏ dvd q Q ⋏ lt (findOrdinal q Q target) (count q)) := by
  simpa [modulusSyntax, BFm.lt, BFm.le, BFm.subst, formula, ← formula_subst, lt, le, dvd, rem] using
    bounded_reflection (Γ := Γ) modulusSyntax ![q, Q, target]

private theorem modulus_hit (q Q target : PTm n)
    (h : Γ ⊢[PRAAx] lt zero q ⋏ dvd q Q ⋏ lt (findOrdinal q Q target) (count q)) :
    Γ ⊢[PRAAx] Search.Finite.applyBody modulusTest q ![Q, target] ≐ zero := by
  rw [modulus_test_at]
  exact (congrMonus (.eqRefl _) ((modulus_reflects q Q target).iffMpr h)).eqTrans (monus_self _)

private theorem modulus_read (q Q target : PTm n)
    (h : Γ ⊢[PRAAx] Search.Finite.applyBody modulusTest q ![Q, target] ≐ zero) :
    Γ ⊢[PRAAx] lt zero q ⋏ dvd q Q ⋏ lt (findOrdinal q Q target) (count q) := by
  rw [modulus_test_at] at h
  exact (modulus_reflects q Q target).iffMp (.orE (bit_cases modulusSyntax ![q, Q, target])
    (.botE _ (succ_ne_zero (a := zero) ((monus_zero one).eqSymm.eqTrans
      ((congrMonus (.eqRefl _) Prf.hyp0).eqSymm.eqTrans h.wk)))) Prf.hyp0)

/-- Reflexivity supplies a hit, so the selected packet changes exactly
to the original retained ordinal. -/
theorem selected_induces (Q target : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hi : Γ ⊢[PRAAx] lt target (count Q)) :
    Γ ⊢[PRAAx] induces (conductor Q target) (primitiveOrdinal Q target) Q target := by
  ipra_rcases (Search.Finite.search_found
    (modulus_hit Q Q target (.andI (Common.one_le_of_pos hQ)
      (.andI (dvd_self' hQ) (ordinal_found Q Q target target hi (changed_index_self Q target hQ hi)))))
    (Order.lt_succ_of_le (le_refl Q))) as ⟨_, hit, _⟩
  ipra_rcases (modulus_read (conductor Q target) Q target hit) as ⟨hpos, hdiv, ho⟩
  exact .andI hpos (.andI hdiv (.andI ho (ordinal_read _ _ _ ho)))

/-- Every inducing retained packet has modulus at least the computed one. -/
theorem conductor_le (q i Q target : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (h : Γ ⊢[PRAAx] induces q i Q target) :
    Γ ⊢[PRAAx] le (conductor Q target) q := by
  unfold induces at h
  ipra_rcases h as ⟨hp, hd, hi, hLift⟩
  exact (Search.Finite.search_found
    (modulus_hit q Q target (.andI hp (.andI hd (ordinal_found q Q target i hi hLift))))
    (Order.lt_succ_of_le (dvd_le' (Common.pos_of_one_le hp) hd hQ))).andE₂.andE₂

/-- A retained packet inducing the selected packet must already have
at least its modulus. This is the native minimal-level property. -/
theorem selected_primitive (d i Q target : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (h : Γ ⊢[PRAAx] induces d i (conductor Q target) (primitiveOrdinal Q target)) :
    Γ ⊢[PRAAx] le (conductor Q target) d := by
  let q := conductor Q target
  let o := primitiveOrdinal Q target
  have hs : Γ ⊢[PRAAx] lt zero q ⋏ dvd q Q ⋏ lt o (count q) ⋏ (changedIndex q Q o ≐ target) :=
    selected_induces Q target hQ ht
  unfold induces at h
  ipra_rcases h as ⟨hpos, hdq, hi, hLift⟩
  ipra_rcases hs as ⟨hqpos, hqQ, _, hTarget⟩
  have hd := Common.pos_of_one_le hpos
  have hq := Common.pos_of_one_le hqpos
  exact conductor_le d i Q target hQ (.andI hpos (.andI (dvd_trans' hd hq hdq hqQ) (.andI hi
    ((changed_index_trans d q Q i hd hq hQ hdq hqQ hi).eqTrans
      (Prf.eqTrans (by
          ipra_congr (changedIndex (var 0) (var 1) (var 2) : PTm 3)
            with [.eqRefl q, .eqRefl Q, hLift] using [subst_changedIndex]) hTarget)))))

/-- The exact original target sample is the original sample of the
selected primitive packet with the target modulus's unit mask. -/
theorem selected_sample (Q target p d : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hi : Γ ⊢[PRAAx] lt target (count Q)) :
    let q := conductor Q target
    let o := primitiveOrdinal Q target
    Γ ⊢[PRAAx] sample Q target p d ≐ sel (eqb (gcd d Q) one) (sample q o p d) qzero := by
  intro q o
  have selected : Γ ⊢[PRAAx] lt zero q ⋏ dvd q Q ⋏ lt o (count q) ⋏ (changedIndex q Q o ≐ target) :=
    selected_induces Q target hQ hi
  ipra_rcases selected as ⟨hpos, hdiv, ho, hLift⟩
  exact Prf.eqTrans (by
      ipra_congr (sample (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl Q, hLift.eqSymm, .eqRefl p, .eqRefl d] using [subst_sample])
    (induced_sample q Q o p d (Common.pos_of_one_le hpos) hQ hdiv ho)

#print axioms selected_induces
#print axioms selected_primitive
#print axioms selected_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimitivePacket
