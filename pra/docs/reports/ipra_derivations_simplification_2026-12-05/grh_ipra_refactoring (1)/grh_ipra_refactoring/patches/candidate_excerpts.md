# Candidate refactorings — excerpt-only diffs

These are uncompiled candidate edits, not an apply-ready patch. The exact-blob-guarded `scripts/make_pilot.py` generates a real unified diff from the pinned checkout. Each hunk below is relative to its own excerpt.

## `Evaluators/Shared/EvaluatorTable.lean`

Original blob: `2a0ecfdc08e86e59980a9d3a86d531fe993b3bfe`

### Excerpt 1

```diff
--- before-excerpt
+++ after-excerpt
@@ -1,30 +1,21 @@
 theorem et_sh_tabPar (N q y : PTm k) :
     Syn.shift (tabPar N q y) = tabPar (Syn.shift N) (Syn.shift q) (Syn.shift y) := by
-  show Syn.shift (pairT N (pairT q y)) = pairT (Syn.shift N) (pairT (Syn.shift q) (Syn.shift y))
-  simp only [shift_pairT]
+  simp only [tabPar, shift_pairT]
 
 theorem et_sh_regPar (N q y a b : PTm k) :
     Syn.shift (regPar N q y a b) =
       regPar (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift a) (Syn.shift b) := by
-  show Syn.shift (pairT (pairT N (pairT q y)) (pairT a b)) =
-    pairT (pairT (Syn.shift N) (pairT (Syn.shift q) (Syn.shift y))) (pairT (Syn.shift a) (Syn.shift b))
-  simp only [shift_pairT]
+  simp only [regPar, shift_pairT]
 
 theorem et_sh_Kt (q b : PTm k) : Syn.shift (regKt q b) = regKt (Syn.shift q) (Syn.shift b) := by
-  show Syn.shift (b * q * Totient.phi q) = Syn.shift b * Syn.shift q * Totient.phi (Syn.shift q)
-  simp only [Syn.shift, PTm.subst_mul, subst_ap2]
+  simp only [regKt, Syn.shift, PTm.subst_mul, subst_ap2]
 
 theorem et_sh_Kp (W : PTm 2) (N q y b : PTm k) :
     Syn.shift (regKp W N q y b) = regKp W (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift b) := by
-  show Syn.shift (b * Totient.phi q * N * inst2 W N y) =
-    Syn.shift b * Totient.phi (Syn.shift q) * Syn.shift N * inst2 W (Syn.shift N) (Syn.shift y)
-  simp only [Syn.shift, PTm.subst_mul, subst_ap2, subst_inst2]
+  simp only [regKp, Syn.shift, PTm.subst_mul, subst_ap2, subst_inst2]
 
 theorem et_sh_Km (W : PTm 2) (N q y a b : PTm k) :
     Syn.shift (regKm W N q y a b) =
       regKm W (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift a) (Syn.shift b) := by
-  show Syn.shift (q * monus (two * b) a * ap2 (sumF (tabB W)) q (pairT N (pairT q y))) =
-    Syn.shift q * monus (two * Syn.shift b) (Syn.shift a) *
-      ap2 (sumF (tabB W)) (Syn.shift q) (pairT (Syn.shift N) (pairT (Syn.shift q) (Syn.shift y)))
-  simp only [Syn.shift, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ,
-      ConciseIPRA.PTm.subst_zero]
+  simp only [regKm, Syn.shift, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_pairT,
+    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
```

## `Primes/Progressions/RetainedCharacterPerronGRHEndpoint.lean`

Original blob: `6d3c4d7eb4cec6fce008b4c94272526e55326ce1`

### Excerpt 1

```diff
--- before-excerpt
+++ after-excerpt
@@ -3,7 +3,8 @@
     (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
       Fm.all (dvd (var 0) reportModulus ⟶ le (var 0) (isqrt reportCutoff) ⟶ new reportCutoff (var 0)))
     (reduce : ∀ {k : ℕ} {Θ : List (Fm PTm k)} (N q : PTm k),
-      (Θ ⊢[PRAAx] le one q) → (Θ ⊢[PRAAx] new N q) → (Θ ⊢[PRAAx] old N q)) :
+      (Θ ⊢[PRAAx] le one q) → (Θ ⊢[PRAAx] le (num 100) N) →
+      (Θ ⊢[PRAAx] new N q) → (Θ ⊢[PRAAx] old N q)) :
     ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
       Fm.all (dvd (var 0) reportModulus ⟶ le (var 0) (isqrt reportCutoff) ⟶ old reportCutoff (var 0)) := by
   refine .impI ?_
@@ -14,7 +15,8 @@
   let Δ := le q (isqrt N) :: dvd q reportModulus :: ([largeRange ⋏ sieveLargeRange] : List (Fm PTm 2)).map Fm.shift
   have hd : Δ ⊢[PRAAx] dvd q reportModulus := Prf.hyp1
   have hs : Δ ⊢[PRAAx] le q (isqrt N) := Prf.hyp0
-  exact reduce N q (shifted_report_modulus hd hs).andE₂.andE₁ ((inputs.allOpen.wk.wk.impE hd).impE hs)
+  have geometry := shifted_report_modulus hd hs
+  exact reduce N q geometry.andE₂.andE₁ geometry.andE₁ ((inputs.allOpen.wk.wk.impE hd).impE hs)
 
 private theorem grh_of_report_inputs
     (test : {n : ℕ} → PTm n → PTm n → Fm PTm n)
@@ -23,15 +25,5 @@
       (Θ ⊢[PRAAx] test N q) → (Θ ⊢[PRAAx] acceptedReports N q))
     (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
       Fm.all (dvd (var 0) reportModulus ⟶ le (var 0) (isqrt reportCutoff) ⟶ test reportCutoff (var 0))) :
-    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
-  apply grh_of_shifted_report_certificates
-  refine .impI ?_
-  have inputs := h.wk.impE Prf.hyp0
-  refine .allI (.impI (.impI ?_))
-  let N := reportCutoff
-  let q : PTm 3 := var 0
-  let Δ := le q (isqrt N) :: dvd q reportModulus :: ([largeRange ⋏ sieveLargeRange] : List (Fm PTm 2)).map Fm.shift
-  have hd : Δ ⊢[PRAAx] dvd q reportModulus := Prf.hyp1
-  have hs : Δ ⊢[PRAAx] le q (isqrt N) := Prf.hyp0
-  have geometry := shifted_report_modulus hd hs
-  exact reduce N q geometry.andE₂.andE₁ geometry.andE₁ ((inputs.allOpen.wk.wk.impE hd).impE hs)
+    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
+  grh_of_shifted_report_certificates (transfer_report_inputs (@acceptedReports) test h reduce)
```

### Excerpt 2

```diff
--- before-excerpt
+++ after-excerpt
@@ -1,2 +1,2 @@
   apply transfer_report_inputs (@remainingReportInputsStrictLeft) (@remainingReportInputsAtFrontier) h
-  intro k Θ N q hq data
+  intro k Θ N q hq _hN data
```

### Excerpt 3

```diff
--- before-excerpt
+++ after-excerpt
@@ -1,2 +1,2 @@
   apply transfer_report_inputs (@remainingReportInputsAtFrontier) (@remainingReportInputsOutsideLocalAxis) h
-  intro k Θ N q hq data
+  intro k Θ N q hq _hN data
```

### Excerpt 4

```diff
--- before-excerpt
+++ after-excerpt
@@ -1,2 +1,2 @@
   apply transfer_report_inputs (@remainingReportInputsOutsideLocalAxis) (@remainingReportInputsOutsideLowBand) h
-  intro k Θ N q hq data
+  intro k Θ N q hq _hN data
```

### Excerpt 5

```diff
--- before-excerpt
+++ after-excerpt
@@ -1,2 +1,2 @@
   apply transfer_report_inputs (@remainingReportInputsOutsideFixedBands) (@remainingReportInputsOutsideFourUnitBand) h
-  intro k Θ N q hq data
+  intro k Θ N q hq _hN data
```

### Excerpt 6

```diff
--- before-excerpt
+++ after-excerpt
@@ -1,2 +1,2 @@
   apply transfer_report_inputs (@remainingReportInputsOutsideFourUnitBand) (@remainingReportInputsOutsideFourUnitBands) h
-  intro k Θ N q hq data
+  intro k Θ N q hq _hN data
```

## `Completion/SourceCoefficientReductionUniqueColumnSums.lean`

Original blob: `d001e1eadb650ed8841fb01000aaa5fa66f211a8`

### Excerpt 1

```diff
--- before-excerpt
+++ after-excerpt
@@ -1,39 +1,17 @@
 private theorem capped_at (p w J y I : PTm n) :
     Γ ⊢[PRAAx] inst2 (cappedBody G) I (data p w J y) ≐ capped G p w J y I := by
-  have read : inst2 (cappedBody G) I (data p w J y) =
-      capped G (fstT (data p w J y)) (fstT (sndT (data p w J y))) (fstT (sndT (sndT (data p w J y))))
-        (sndT (sndT (sndT (data p w J y)))) I := by
-    rw [cappedBody, inst2, subst_capped]
-    simp only [subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
-  rw [read]
-  have t1 := snd_pair (Γ := Γ) p (pairT w (pairT J y))
-  have t2 := t1.sndE
-  unfold data
-  ipra_congr (capped G (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
-    with [fst_pair p (pairT w (pairT J y)), t1.fstE, t2.fstE, t2.sndE, .eqRefl I] using [subst_capped]
+  simpa [cappedBody, inst2, data, pairVector, pairVectorField, subst_capped] using
+    (subst_pairVector_eq (Γ := Γ) (k := 3)
+      (capped G (var 1) (var 2) (var 3) (var 4) (var 0) : PTm 5) I ![p, w, J, y])
 
 private theorem increment_at (p w J y I : PTm n) :
     Γ ⊢[PRAAx] inst2 (incrementBody G) I (data p w J y) ≐ increment G p w J y I := by
-  have read : inst2 (incrementBody G) I (data p w J y) =
-      increment G (fstT (data p w J y)) (fstT (sndT (data p w J y))) (fstT (sndT (sndT (data p w J y))))
-        (sndT (sndT (sndT (data p w J y)))) I := by
-    rw [incrementBody, inst2, subst_increment]
-    simp only [subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
-  rw [read]
-  have t1 := snd_pair (Γ := Γ) p (pairT w (pairT J y))
-  have t2 := t1.sndE
-  unfold data
-  ipra_congr (increment G (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
-    with [fst_pair p (pairT w (pairT J y)), t1.fstE, t2.fstE, t2.sndE, .eqRefl I] using [subst_increment]
+  simpa [incrementBody, inst2, data, pairVector, pairVectorField, subst_increment] using
+    (subst_pairVector_eq (Γ := Γ) (k := 3)
+      (increment G (var 1) (var 2) (var 3) (var 4) (var 0) : PTm 5) I ![p, w, J, y])
 
 theorem shortened_at (p w y j : PTm n) :
     Γ ⊢[PRAAx] inst2 (shortenedBody G) j (pairT p (pairT w y)) ≐ shortened G p w y j := by
-  have read : inst2 (shortenedBody G) j (pairT p (pairT w y)) =
-      shortened G (fstT (pairT p (pairT w y))) (fstT (sndT (pairT p (pairT w y)))) (sndT (sndT (pairT p (pairT w y))))
-        j := by
-    rw [shortenedBody, inst2, subst_shortened]
-    simp only [subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
-  rw [read]
-  have t1 := snd_pair (Γ := Γ) p (pairT w y)
-  ipra_congr (shortened G (var 0) (var 1) (var 2) (var 3) : PTm 4)
-    with [fst_pair p (pairT w y), t1.fstE, t1.sndE, .eqRefl j] using [subst_shortened]
+  simpa [shortenedBody, inst2, pairVector, pairVectorField, subst_shortened] using
+    (subst_pairVector_eq (Γ := Γ) (k := 2)
+      (shortened G (var 1) (var 2) (var 3) (var 0) : PTm 4) j ![p, w, y])
```

