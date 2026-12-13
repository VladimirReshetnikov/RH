import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitLiteral

/-! Conjugation may append arbitrary entries before the ordinary source library is added.
The programmed addresses lie in the original block at every precision. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append append_length)
open TerminalLatticeSample (library libraryBody literal pool get literal_value)
open TerminalGeneratorProjection (target subst_target)
open SourceCoefficientReductionSignedScalar (signed_zero signed_one)
open SourceCoefficientReductionUniqueDescent (signed_natural)

namespace SpreadPacketLiteral

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem preserve_twice (F m L E J u j : PTm n) (h : Γ ⊢[PRAAx] lt j (length L)) :
    Γ ⊢[PRAAx] get (pool F m (append (append L E) J) u) j ≐ get (pool F m L u) j := by
  have h' := lt_of_lt_of_le h (le_congr (.eqRefl _) (append_length L E).eqSymm (le_add_right _ _))
  exact (preserve F m (append L E) J u j h').eqTrans (preserve F m L E u j h)

theorem available_append (F m L E N A u i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (ha : Γ ⊢[PRAAx] le one A) :
    let W := pool F m (library (append (library L m A) E) m N) u
    Γ ⊢[PRAAx] labels W m i (literal L zero zero) (literal L one zero) (literal L A zero) A := by
  intro W
  let J := sequence libraryBody (succ (pairT N N)) m
  have get_at (p : PTm n) (hp : Γ ⊢[PRAAx] le p A) :
      Γ ⊢[PRAAx] target (get W (literal L p zero)) m i ≐ SourceCoefficientReductionSignedScalar.signed p zero := by
    change Γ ⊢[PRAAx] target (get (pool F m (append (append (library L m A) E) J) u)
      (literal L p zero)) m i ≐ _
    ipra_rw [preserve_twice F m (library L m A) E J u _ (address_lt L m A p zero hp (zero_le _))]
      using [subst_target]
    exact literal_value F m L A u i p zero hi hp (zero_le _)
  exact .andI ((get_at _ (zero_le _)).eqTrans signed_zero)
    (.andI ((get_at _ ha).eqTrans signed_one) ((get_at _ (le_refl _)).eqTrans (signed_natural _)))

#print axioms preserve_twice
#print axioms available_append

end SpreadPacketLiteral

namespace TerminalLatticeSample.OrbitSample

open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadPacketAction (Levels)
open SpreadPacketLiteral (reads available_append)

variable {Γ : List (Fm PTm 1)} {s : Inputs} {t : PTm 1}

def extendedSeed (p : OrbitSample s t) (B E : PTm 1) : OrbitSample s t :=
  let q := p.literalSeed B
  {q with L₀ := append q.L₀ E}

theorem extended_reads (p : OrbitSample s t) (L : Levels 1) (D R B E : PTm 1)
    (hi : Γ ⊢[PRAAx] lt p.i p.a.degree) (hb : Γ ⊢[PRAAx] le one B) :
    let u := (p.extendedSeed B E).reflectedSample L D R
    Γ ⊢[PRAAx] reads zeroReader oneReader amplitudeReader u.W u.a.degree u.i u.inner B := by
  intro u
  have e : Γ ⊢[PRAAx] inst1 backReader u.inner ≐ u.payload :=
    back_at u.j₀ u.d u.R u.m u.key u.payload
  have data : Γ ⊢[PRAAx] inst1 literalData u.inner ≐ pairT p.L₀ B := by
    unfold inst1 literalData
    simp only [subst_sndT]
    exact e.sndE.sndE
  have h := pointers _ _ _ data
  unfold reads
  ipra_rw [h.andE₁,h.andE₂.andE₁,h.andE₂.andE₂] using [SpreadPacketLiteral.subst_labels]
  exact available_append u.a.generator p.a.degree p.L₀ E u.N B u.u p.i hi hb

#print axioms extended_reads

end TerminalLatticeSample.OrbitSample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
