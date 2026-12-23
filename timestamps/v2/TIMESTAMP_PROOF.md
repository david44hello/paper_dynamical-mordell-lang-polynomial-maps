# Cryptographic Timestamp Proof — paper_dynamical-mordell-lang-polynomial-maps (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_dynamical-mordell-lang-polynomial-maps (v2)`
- **Proof Package Generated:** `2026-12-23 11:37:13 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `51750396e987ff9d2ee8063f13c0fdb06b9ee2317377d090e0c4fa1bf1a046b0`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:37:11 UTC** (signed by DigiCert, serial `0x7F8D9F39A8388C6DA56D46388C4FADE9`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:37 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `dynamical_mordell_lang_polynomial_maps_v2_frozen.pdf` | 527,465 | `2962ca8d07d391c29816cecb9cba02fb4d5c79851d2547d002d53fef25fb2f1e` |
| `dynamical_mordell_lang_polynomial_maps_v2.tex` | 57,223 | `7f68b62ae8c233c66e7828b0b1fd6a0e5c13ba8cd35eeeb3005e05d608d83a22` |
| `dynamical_mordell_lang_polynomial_maps_v2_source.zip` | 20,009 | `3a82f6cee85b5ca66b8f9e1b17caa7bcbd8f397d21c6fde5900de66950c6d61a` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `51750396e987ff9d2ee8063f13c0fdb06b9ee2317377d090e0c4fa1bf1a046b0`) at **`2026-12-23 11:37:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `dynamical_mordell_lang_polynomial_maps_v2_frozen.pdf.tsr` certifies `dynamical_mordell_lang_polynomial_maps_v2_frozen.pdf` (SHA-256 `2962ca8d07d391c29816cecb9cba02fb4d5c79851d2547d002d53fef25fb2f1e`) at **`2026-12-23 11:37:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `51750396e987ff9d2ee8063f13c0fdb06b9ee2317377d090e0c4fa1bf1a046b0`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:37 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `dynamical_mordell_lang_polynomial_maps_v2_frozen.pdf.ots` certifies `dynamical_mordell_lang_polynomial_maps_v2_frozen.pdf` (SHA-256 `2962ca8d07d391c29816cecb9cba02fb4d5c79851d2547d002d53fef25fb2f1e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:37 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25563227
- **GitHub:** https://github.com/david44hello/paper_dynamical-mordell-lang-polynomial-maps/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25563227`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_dynamical-mordell-lang-polynomial-maps/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_dynamical-mordell-lang-polynomial-maps`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_dynamical-mordell-lang-polynomial-maps (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `dynamical_mordell_lang_polynomial_maps_v2_frozen.pdf` and `dynamical_mordell_lang_polynomial_maps_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
