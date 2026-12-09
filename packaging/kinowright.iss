; kinowright.iss -- Inno Setup script for the Kinowright Windows installer.
; Built by the GitHub Action:  ISCC /DAppVersion=1.2.3 packaging\kinowright.iss
; Expects the PyInstaller output at <repo>\dist\Kinowright.exe

#ifndef AppVersion
  #define AppVersion "1.1.0"
#endif
#define AppName "Kinowright"
#define AppExe "Kinowright.exe"
#define RepoRoot ".."

[Setup]
; Keep this GUID forever: it is how Windows recognises upgrades of the same app.
AppId={{B6F3C1A2-7D4E-6F5A-9C21-3E8A5D0B7F14}
AppName={#AppName}
AppVersion={#AppVersion}
AppPublisher=Kinowright
DefaultDirName={autopf}\{#AppName}
DefaultGroupName={#AppName}
UninstallDisplayIcon={app}\{#AppExe}
OutputDir={#RepoRoot}\installer
OutputBaseFilename=Kinowright-{#AppVersion}-windows-x64-setup
Compression=lzma2/max
SolidCompression=yes
WizardStyle=modern
ArchitecturesAllowed=x64compatible
ArchitecturesInstallIn64BitMode=x64compatible
ChangesAssociations=yes
DisableProgramGroupPage=yes
; Per-user install by default (no admin prompt); the user can choose "all users" in the first dialog.
PrivilegesRequired=lowest
PrivilegesRequiredOverridesAllowed=dialog
#if FileExists(RepoRoot + "\icons\app.ico")
SetupIconFile={#RepoRoot}\icons\app.ico
#endif
#if FileExists(RepoRoot + "\LICENSE")
LicenseFile={#RepoRoot}\LICENSE
#endif

[Languages]
Name: "english"; MessagesFile: "compiler:Default.isl"

[Tasks]
Name: "desktopicon"; Description: "{cm:CreateDesktopIcon}"; GroupDescription: "{cm:AdditionalIcons}"; Flags: unchecked
Name: "assockwx"; Description: "Associate .kwx script files with {#AppName}"; GroupDescription: "File associations:"
Name: "assockwxt"; Description: "Associate .kwxt template files with {#AppName}"; GroupDescription: "File associations:"
Name: "assocosf"; Description: "Associate .osf (Open Screenplay Format) files with {#AppName}"; GroupDescription: "File associations:"; Flags: unchecked

[Files]
Source: "{#RepoRoot}\dist\{#AppExe}"; DestDir: "{app}"; Flags: ignoreversion
Source: "{#RepoRoot}\icons\kwx.ico"; DestDir: "{app}"; Flags: ignoreversion
Source: "{#RepoRoot}\icons\kwxt.ico"; DestDir: "{app}"; Flags: ignoreversion

[Icons]
Name: "{group}\{#AppName}"; Filename: "{app}\{#AppExe}"
Name: "{group}\Uninstall {#AppName}"; Filename: "{uninstallexe}"
Name: "{autodesktop}\{#AppName}"; Filename: "{app}\{#AppExe}"; Tasks: desktopicon

[Registry]
; ProgID
Root: HKA; Subkey: "Software\Classes\Kinowright.Script"; ValueType: string; ValueName: ""; ValueData: "Kinowright Script"; Flags: uninsdeletekey
Root: HKA; Subkey: "Software\Classes\Kinowright.Script\DefaultIcon"; ValueType: string; ValueName: ""; ValueData: "{app}\kwx.ico"
Root: HKA; Subkey: "Software\Classes\Kinowright.Script\shell\open\command"; ValueType: string; ValueName: ""; ValueData: """{app}\{#AppExe}"" ""%1"""
Root: HKA; Subkey: "Software\Classes\Kinowright.Template"; ValueType: string; ValueName: ""; ValueData: "Kinowright Template"; Flags: uninsdeletekey
Root: HKA; Subkey: "Software\Classes\Kinowright.Template\DefaultIcon"; ValueType: string; ValueName: ""; ValueData: "{app}\kwxt.ico"
Root: HKA; Subkey: "Software\Classes\Kinowright.Template\shell\open\command"; ValueType: string; ValueName: ""; ValueData: """{app}\{#AppExe}"" ""%1"""
; Extensions
Root: HKA; Subkey: "Software\Classes\.kwxt"; ValueType: string; ValueName: ""; ValueData: "Kinowright.Template"; Flags: uninsdeletevalue; Tasks: assockwxt
Root: HKA; Subkey: "Software\Classes\.kwxt\OpenWithProgids"; ValueType: string; ValueName: "Kinowright.Template"; ValueData: ""; Flags: uninsdeletevalue; Tasks: assockwxt
Root: HKA; Subkey: "Software\Classes\.kwx"; ValueType: string; ValueName: ""; ValueData: "Kinowright.Script"; Flags: uninsdeletevalue; Tasks: assockwx
Root: HKA; Subkey: "Software\Classes\.kwx\OpenWithProgids"; ValueType: string; ValueName: "Kinowright.Script"; ValueData: ""; Flags: uninsdeletevalue; Tasks: assockwx
Root: HKA; Subkey: "Software\Classes\.osf"; ValueType: string; ValueName: ""; ValueData: "Kinowright.Script"; Flags: uninsdeletevalue; Tasks: assocosf

[Run]
Filename: "{app}\{#AppExe}"; Description: "{cm:LaunchProgram,{#AppName}}"; Flags: nowait postinstall skipifsilent
