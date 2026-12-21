import Nine.Data0
import Nine.Data1
import Nine.Data2
import Nine.Data3

/-! Kernel verification of the certificate. `decide +kernel` evaluates the checker in the Lean
kernel; it uses no compiled code and adds no axiom. -/

namespace Nine

theorem ok0 : ∀ s ∈ data0, s.ok = true := by decide +kernel
theorem ok1 : ∀ s ∈ data1, s.ok = true := by decide +kernel
theorem ok2 : ∀ s ∈ data2, s.ok = true := by decide +kernel
theorem ok3 : ∀ s ∈ data3, s.ok = true := by decide +kernel

/-- The whole certificate. -/
def cert : List Simp := data0 ++ data1 ++ data2 ++ data3

theorem cert_ok : ∀ s ∈ cert, s.ok = true := by
  intro s hs
  simp only [cert, List.mem_append] at hs
  rcases hs with ((h | h) | h) | h
  · exact ok0 s h
  · exact ok1 s h
  · exact ok2 s h
  · exact ok3 s h

/-- The cells `(b₀, j, l, p)` treated in the certificate. -/
def keys : List Nat := cert.map Simp.key

theorem keys_cover : ((List.range 4).all fun b0 => (List.range 8).all fun j =>
    (List.range 8).all fun l => (List.range 6).all fun p =>
      !(inside b0 j l p) || keys.contains (key b0 j l p)) = true := by decide +kernel

theorem bounds : (cert.all fun s =>
    Nat.blt s.b0 4 && Nat.blt s.j 8 && Nat.blt s.l 8 && Nat.blt s.p 6) = true := by decide +kernel

/-- Every simplex of the region is in the certificate. -/
theorem cert_covers {b0 j l p : Nat} (hb : b0 < 4) (hj : j < 8) (hl : l < 8) (hp : p < 6)
    (h : inside b0 j l p = true) :
    ∃ s ∈ cert, s.b0 = b0 ∧ s.j = j ∧ s.l = l ∧ s.p = p := by
  have h1 := keys_cover
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_iff_mem, keys, List.mem_map] at h1
  rcases h1 b0 hb j hj l hl p hp with h2 | ⟨s, hs, hk⟩
  · rw [h] at h2; cases h2
  · have h3 := bounds
    simp only [List.all_eq_true, Bool.and_eq_true, Nat.blt_eq] at h3
    obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h3 s hs
    simp only [Simp.key, key] at hk
    exact ⟨s, hs, by omega, by omega, by omega, by omega⟩

end Nine
