# Cryptographic Timestamp Proof — paper_2d-thermal-triviality-perturbed-spins-fermions (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_2d-thermal-triviality-perturbed-spins-fermions (v3)`
- **Proof Package Generated:** `2026-12-26 18:57:14 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `df0c488d4050f4487777b4215511fee636376d9cdd392de982796fe9762f474d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 18:57:08 UTC** (signed by DigiCert, serial `0x59F784E7E6DEC2965B71595765B77AFB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 18:57 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `2d_thermal_triviality_perturbed_spins_fermions_v3.pdf` | 507,461 | `259fb111655e63580b983f53e4e4d856bbdb356fa0180c8f8c18da2ca6240a39` |
| `2d_thermal_triviality_perturbed_spins_fermions_v3.tex` | 97,134 | `8fa699be341341ba5e548c22af695ca08ee84b92afea9a56f6096b6d6a12c2fc` |
| `2d_thermal_triviality_perturbed_spins_fermions_v3_source.zip` | 32,233 | `0d68326e63fca560bf7f2ecac7a0c28fbd1ceab74f8b0baaecc187af41753a9d` |
| `lean/README.md` | 13,241 | `61c0e07fd59007075649893a4f0527947e7a9659d48f17862a9e5bef9bc64879` |
| `lean/WHAT_TO_READ.md` | 30,488 | `e1d53d683e8f89a6f57c0680376bd275882c633174a37ef4e35b6c359fe19fbc` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `df0c488d4050f4487777b4215511fee636376d9cdd392de982796fe9762f474d`) at **`2026-12-26 18:57:08 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `2d_thermal_triviality_perturbed_spins_fermions_v3.pdf.tsr` certifies `2d_thermal_triviality_perturbed_spins_fermions_v3.pdf` (SHA-256 `259fb111655e63580b983f53e4e4d856bbdb356fa0180c8f8c18da2ca6240a39`) at **`2026-12-26 18:57:08 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `df0c488d4050f4487777b4215511fee636376d9cdd392de982796fe9762f474d`) — **Pending Bitcoin confirmation — submitted 2026-12-26 18:57 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `2d_thermal_triviality_perturbed_spins_fermions_v3.pdf.ots` certifies `2d_thermal_triviality_perturbed_spins_fermions_v3.pdf` (SHA-256 `259fb111655e63580b983f53e4e4d856bbdb356fa0180c8f8c18da2ca6240a39`) — **Pending Bitcoin confirmation — submitted 2026-12-26 18:57 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **GitHub:** https://github.com/david44hello/paper_2d-thermal-triviality-perturbed-spins-fermions/releases/tag/v3
- **Wayback Machine** (`https://github.com/david44hello/paper_2d-thermal-triviality-perturbed-spins-fermions/releases/tag/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_2d-thermal-triviality-perturbed-spins-fermions`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_2d-thermal-triviality-perturbed-spins-fermions (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `2d_thermal_triviality_perturbed_spins_fermions_v3.pdf` and `2d_thermal_triviality_perturbed_spins_fermions_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
