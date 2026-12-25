import KSums.TieSound
import KSums.TreeC191
import KSums.TreeC192
import KSums.TreeC193

/-! # The search tree of box C19, its pieces put together, written by `kernel2/gentree.py` -/

namespace KSums

theorem hC19 : nth scC19.h 0 = 0 := by decide +kernel

theorem topC19 : scC19.top 36 92 = true := by decide +kernel

theorem pC190 : scC19.TieOK qC190 := Prob.run_ok hC19 (by simp) rC190
theorem pC191 : scC19.TieOK qC191 := Prob.run_ok hC19 (by simp [pC190]) rC191
theorem pC192 : scC19.TieOK qC192 := Prob.run_ok hC19 (by simp) rC192
theorem pC193 : scC19.TieOK qC193 := Prob.run_ok hC19 (by simp) rC193
theorem pC194 : scC19.TieOK qC194 := Prob.run_ok hC19 (by simp) rC194
theorem pC195 : scC19.TieOK qC195 := Prob.run_ok hC19 (by simp [pC194]) rC195
theorem pC196 : scC19.TieOK qC196 := Prob.run_ok hC19 (by simp) rC196
theorem pC197 : scC19.TieOK qC197 := Prob.run_ok hC19 (by simp) rC197
theorem pC198 : scC19.TieOK qC198 := Prob.run_ok hC19 (by simp) rC198
theorem pC199 : scC19.TieOK qC199 := Prob.run_ok hC19 (by simp) rC199
theorem pC1910 : scC19.TieOK qC1910 := Prob.run_ok hC19 (by simp) rC1910
theorem pC1911 : scC19.TieOK qC1911 := Prob.run_ok hC19 (by simp [pC1910]) rC1911
theorem pC1912 : scC19.TieOK qC1912 := Prob.run_ok hC19 (by simp) rC1912
theorem pC1913 : scC19.TieOK qC1913 := Prob.run_ok hC19 (by simp [pC1912]) rC1913
theorem pC1914 : scC19.TieOK qC1914 := Prob.run_ok hC19 (by simp) rC1914
theorem pC1915 : scC19.TieOK qC1915 := Prob.run_ok hC19 (by simp) rC1915
theorem pC1916 : scC19.TieOK qC1916 := Prob.run_ok hC19 (by simp [pC1914, pC1915]) rC1916
theorem pC1917 : scC19.TieOK qC1917 := Prob.run_ok hC19 (by simp) rC1917
theorem pC1918 : scC19.TieOK qC1918 := Prob.run_ok hC19 (by simp) rC1918
theorem pC1919 : scC19.TieOK qC1919 := Prob.run_ok hC19 (by simp [pC1917, pC1918]) rC1919
theorem pC1920 : scC19.TieOK qC1920 := Prob.run_ok hC19 (by simp) rC1920
theorem pC1921 : scC19.TieOK qC1921 := Prob.run_ok hC19 (by simp) rC1921
theorem pC1922 : scC19.TieOK qC1922 := Prob.run_ok hC19 (by simp) rC1922
theorem pC1923 : scC19.TieOK qC1923 := Prob.run_ok hC19 (by simp) rC1923
theorem pC1924 : scC19.TieOK qC1924 := Prob.run_ok hC19 (by simp [pC1923]) rC1924
theorem pC1925 : scC19.TieOK qC1925 := Prob.run_ok hC19 (by simp) rC1925
theorem pC1926 : scC19.TieOK qC1926 := Prob.run_ok hC19 (by simp [pC1925]) rC1926
theorem pC1927 : scC19.TieOK qC1927 := Prob.run_ok hC19 (by simp) rC1927
theorem pC1928 : scC19.TieOK qC1928 := Prob.run_ok hC19 (by simp) rC1928
theorem pC1929 : scC19.TieOK qC1929 := Prob.run_ok hC19 (by simp) rC1929
theorem pC1930 : scC19.TieOK qC1930 := Prob.run_ok hC19 (by simp) rC1930
theorem pC1931 : scC19.TieOK qC1931 := Prob.run_ok hC19 (by simp) rC1931
theorem pC1932 : scC19.TieOK qC1932 := Prob.run_ok hC19 (by simp) rC1932
theorem pC1933 : scC19.TieOK qC1933 := Prob.run_ok hC19 (by simp) rC1933
theorem pC1934 : scC19.TieOK qC1934 := Prob.run_ok hC19 (by simp) rC1934
theorem pC1935 : scC19.TieOK qC1935 := Prob.run_ok hC19 (by simp) rC1935
theorem pC1936 : scC19.TieOK qC1936 := Prob.run_ok hC19 (by simp) rC1936
theorem pC1937 : scC19.TieOK qC1937 := Prob.run_ok hC19 (by simp) rC1937
theorem pC1938 : scC19.TieOK qC1938 := Prob.run_ok hC19 (by simp) rC1938
theorem pC1939 : scC19.TieOK qC1939 := Prob.run_ok hC19 (by simp) rC1939
theorem pC1940 : scC19.TieOK qC1940 := Prob.run_ok hC19 (by simp) rC1940
theorem pC1941 : scC19.TieOK qC1941 := Prob.run_ok hC19 (by simp [pC1940]) rC1941
theorem pC1942 : scC19.TieOK qC1942 := Prob.run_ok hC19 (by simp) rC1942
theorem pC1943 : scC19.TieOK qC1943 := Prob.run_ok hC19 (by simp) rC1943
theorem pC1944 : scC19.TieOK qC1944 := Prob.run_ok hC19 (by simp) rC1944
theorem pC1945 : scC19.TieOK qC1945 := Prob.run_ok hC19 (by simp) rC1945
theorem pC1946 : scC19.TieOK qC1946 := Prob.run_ok hC19 (by simp) rC1946
theorem pC1947 : scC19.TieOK qC1947 := Prob.run_ok hC19 (by simp) rC1947
theorem pC1948 : scC19.TieOK qC1948 := Prob.run_ok hC19 (by simp [pC1946, pC1947]) rC1948
theorem pC1949 : scC19.TieOK qC1949 := Prob.run_ok hC19 (by simp) rC1949
theorem kC190 : scC19.Cl nC190 := SC.runT_ok hC19 (by simp) (by simp) cC190
theorem kC191 : scC19.Cl nC191 := SC.runT_ok hC19 (by simp [kC190]) (by simp [pC191, pC192]) cC191
theorem kC192 : scC19.Cl nC192 := SC.runT_ok hC19 (by simp) (by simp [pC193, pC195, pC196, pC197, pC198, pC199, pC1911, pC1913, pC1916, pC1919]) cC192
theorem kC193 : scC19.Cl nC193 := SC.runT_ok hC19 (by simp) (by simp [pC1920, pC1921, pC1922, pC1924, pC1926, pC1927, pC1928, pC1929, pC1930, pC1931, pC1932, pC1933, pC1934, pC1935, pC1936, pC1937, pC1938, pC1939, pC1941]) cC193
theorem kC194 : scC19.Cl (root true 36) := SC.runT_ok hC19 (by simp [kC191, kC192, kC193]) (by simp) cC194
theorem kC195 : scC19.Cl nC195 := SC.runT_ok hC19 (by simp) (by simp [pC1942, pC1943, pC1944, pC1945, pC1948, pC1949]) cC195
theorem kC196 : scC19.Cl (root false 36) := SC.runT_ok hC19 (by simp [kC195]) (by simp) cC196

/-- The two first nodes of box C19. -/
theorem searchC19 : scC19.Cl (root true 36) ∧ scC19.Cl (root false 36) := ⟨kC194, kC196⟩

end KSums
